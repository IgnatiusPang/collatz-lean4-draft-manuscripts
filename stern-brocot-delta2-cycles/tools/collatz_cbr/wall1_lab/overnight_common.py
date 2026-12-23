"""Shared loop-free primitives, type aliases, and helpers across overnight `wall1_lab` rounds.

Consolidates duplicated exact arithmetic, valuation, statistics, bit-polytope scheduling,
sparse-CSC construction, exact `Fraction` conversion, and strict-ballot survivor counting
helpers shared by `DE-0298` through `DE-0318` modules inside `wall1_lab/`.

Zero imperative loops, Python 3.9.6-safe, `HAS_SCIPY`-guarded, leaf-level (imports only
stdlib, `.models.ShortcutMap`, `.round_triage_common.mean_float`, and optional `scipy.sparse`).
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain
import math
from typing import Callable, Dict, List, Sequence, Tuple

from .models import ShortcutMap
from .round_triage_common import mean_float

try:
    from scipy.sparse import csc_matrix as _scipy_csc_matrix

    HAS_SCIPY = True
except ImportError:  # pragma: no cover - optional runtime dependency
    _scipy_csc_matrix = None
    HAS_SCIPY = False

FloatRow = Tuple[List[Tuple[int, float]], float]
FracRow = Tuple[Dict[int, Fraction], Fraction]
SparseIntRow = Tuple[Tuple[int, int], ...]
IntIneq = Tuple[SparseIntRow, int]
Clause = Tuple[int, ...]

MAP_SPECS_9: Tuple[Tuple[str, int, int, bool], ...] = (
    ("3x+1", 3, 1, True),
    ("3x-1_raw", 3, -1, False),
    ("3x-1_exc", 3, -1, True),
    ("3x+5", 3, 5, True),
    ("3x+13", 3, 13, True),
    ("3x+17", 3, 17, True),
    ("3x-23", 3, -23, True),
    ("3x+25", 3, 25, True),
    ("5x+1", 5, 1, False),
)


def pop2(val: int) -> int:
    """Return binary popcount of `|val|` (Python 3.9.6-safe; no `int.bit_count()`)."""
    return bin(abs(int(val))).count("1")


def sign_int(val: int) -> int:
    """Return `-1`, `0`, or `+1` for integer `val`."""
    return 1 if val > 0 else (-1 if val < 0 else 0)


def gcd_seq(vals: Sequence[int]) -> int:
    """Return the nonnegative GCD across all integers in `vals` (`0` if empty)."""
    return reduce(math.gcd, map(abs, vals), 0)


def v2_mod(val: int, k_bits: int) -> int:
    """Return `min(v_2(val), k_bits)` via exact `mod 2^{k_bits}` trailing-zero extraction."""
    v = int(val) % (1 << int(k_bits))
    return int(k_bits) if v == 0 else ((v & -v).bit_length() - 1)


def vp_int(val: int, p: int) -> int:
    """Return exact `p`-adic valuation `v_p(val)` for nonzero integer `val`."""
    n = abs(int(val))
    p_i = int(p)
    if n == 0:
        raise ValueError("vp_int is undefined for 0")
    if p_i < 2:
        raise ValueError("prime base p must be >= 2")

    def _step(acc: Tuple[int, int, bool], _i: int) -> Tuple[int, int, bool]:
        cur, cnt, alive = acc
        if not alive or (cur % p_i) != 0:
            return (cur, cnt, False)
        return (cur // p_i, cnt + 1, True)

    return int(reduce(_step, range(n.bit_length() + 1), (n, 0, True))[1])


def vp_frac(val: Fraction, p: int, zero_sentinel: int = 10 ** 6) -> int:
    """Return exact `p`-adic valuation of rational `val`, or `zero_sentinel` at `0`."""
    if val == 0:
        return zero_sentinel
    return vp_int(abs(val.numerator), p) - vp_int(val.denominator, p)


def pearson_corr(xs: Sequence[float], ys: Sequence[float], min_len: int = 2) -> float:
    """Return Pearson correlation between `xs` and `ys`, or `0.0` when degenerate."""
    n = min(len(xs), len(ys))
    if n < min_len:
        return 0.0
    xs_s = xs[:n]
    ys_s = ys[:n]
    mx = mean_float(xs_s)
    my = mean_float(ys_s)
    dx = tuple(map(lambda x: x - mx, xs_s))
    dy = tuple(map(lambda y: y - my, ys_s))
    num = sum(map(lambda ab: ab[0] * ab[1], zip(dx, dy)))
    denom = math.sqrt(sum(map(lambda a: a * a, dx)) * sum(map(lambda b: b * b, dy)))
    return (num / denom) if denom > 1e-12 else 0.0


def interval_separated(
    champs: Sequence[float],
    foils: Sequence[float],
    eps: float = 1e-9,
) -> bool:
    """Return True iff the closed value ranges of `champs` and `foils` are strictly disjoint."""
    if not champs or not foils:
        return False
    return (max(champs) + eps < min(foils)) or (min(champs) > max(foils) + eps)


def bit_widths_schedule(a_val: int, c_val: int, bits_b: int, horizon_l: int) -> Tuple[int, ...]:
    """Exact upper-bound bit-widths `W_t` along `t = 0..horizon_l`."""
    c_pos = max(0, c_val)
    hi_seq = reduce(
        lambda acc, _t: acc + ((a_val * acc[-1] + c_pos) // 2,),
        range(horizon_l),
        ((1 << bits_b) - 1,),
    )
    return tuple(map(lambda h: max(1, h.bit_length()), hi_seq))


def odd_step_components(a_val: int, c_val: int, x_val: int) -> Tuple[int, int, int]:
    """Return `(x_next, mid_val, carry_delta)` for exact odd shortcut map `(a * x + c) / 2`."""
    if a_val == 3 and c_val >= -1 and (c_val & 1) == 1:
        delta = (c_val + 1) // 2
        mid = x_val + (x_val >> 1) + (delta & 1)
        return (mid + (delta & ~1), mid, delta)
    if a_val == 5 and c_val == 1:
        nxt = (x_val << 1) + (x_val >> 1) + 1
        return (nxt, nxt, 1)
    raise ValueError(f"Unsupported odd-step map ({a_val}, {c_val})")


def rows_to_csc(rows: Sequence[FloatRow], n_cols: int) -> object:
    """Convert sparse `FloatRow` constraints into a `scipy.sparse.csc_matrix`."""
    if not HAS_SCIPY or _scipy_csc_matrix is None:
        raise RuntimeError("scipy is required for rows_to_csc")
    trips = tuple(
        chain.from_iterable(
            map(lambda ir: tuple(map(lambda tv: (ir[0], tv[0], tv[1]), ir[1][0])), enumerate(rows))
        )
    )
    if not trips:
        return _scipy_csc_matrix((len(rows), n_cols), dtype=float)
    return _scipy_csc_matrix(
        (
            list(map(lambda t: t[2], trips)),
            (list(map(lambda t: t[0], trips)), list(map(lambda t: t[1], trips))),
        ),
        shape=(len(rows), n_cols),
        dtype=float,
    )


def to_frac_exact(val: float, max_denom: int = 1000000) -> Fraction:
    """Convert float `val` to an exact `Fraction` snapping near-integers within `1e-12`."""
    return Fraction(int(round(val))) if abs(val - round(val)) < 1e-12 else Fraction(val).limit_denominator(max_denom)


def float_row_to_frac(row: FloatRow, max_denom: int = 1000000) -> FracRow:
    """Convert a sparse `FloatRow` into a canonical zero-pruned exact `FracRow`."""
    acc: Dict[int, Fraction] = {}
    reduce(
        lambda _u, tv: acc.__setitem__(tv[0], acc.get(tv[0], Fraction(0)) + to_frac_exact(tv[1], max_denom)),
        row[0],
        None,
    )
    return (dict(filter(lambda kv: kv[1] != 0, acc.items())), to_frac_exact(row[1], max_denom))


def var_step_index(name: str) -> int:
    """Extract temporal step index `t` from bit-polytope variable name (`x_t_i` / `c<t>_...`), else `9999`."""
    parts = name.split("_")
    if len(parts) == 3 and parts[0] == "x" and parts[1].isdigit():
        return int(parts[1])
    if len(parts) == 3 and parts[0][1:].isdigit():
        return int(parts[0][1:])
    return 9999


def cap_foil_horizon(a_val: int, c_val: int, horizon_l: int, dyadic: bool) -> int:
    """Apply canonical dyadic foil horizon caps matching Round 1 (`3x+5 <= 24`, `5x+1 <= 16`)."""
    if not dyadic:
        return horizon_l
    if a_val == 3 and c_val == 5:
        return min(horizon_l, 24)
    if a_val == 5:
        return min(horizon_l, 16)
    return horizon_l


def exact_strict_surv_count(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    dyadic: bool,
    excise_x0: Tuple[int, ...] = (),
) -> int:
    """Count odd positive seeds surviving strict ballot `3^m > 2^t` for all `1 <= t <= horizon_l`."""
    lo = ((1 << (bits_b - 1)) + 1) if dyadic else 1
    poles = frozenset(excise_x0)
    smap = ShortcutMap(a_val, c_val)

    def _surv(x0: int) -> int:
        def _step(acc: Tuple[int, int, bool], t: int) -> Tuple[int, int, bool]:
            xc, mc, ok = acc
            if not ok or xc <= 0:
                return (xc, mc, False)
            mn = mc + (xc & 1)
            return (smap.step(xc), mn, (3 ** mn) > (1 << t))

        return int(reduce(_step, range(1, horizon_l + 1), (x0, 0, True))[2])

    return sum(map(_surv, filter(lambda x: x not in poles, range(lo, 1 << bits_b, 2))))


def bit_positions(mask: int) -> Tuple[int, ...]:
    """Return ascending set bit indices of nonnegative integer `mask` (Python 3.9.6-safe)."""
    if mask <= 0:
        return ()
    return tuple(filter(lambda i: (mask >> i) & 1, range(mask.bit_length())))


def scatter_bits(idx: int, positions: Sequence[int]) -> int:
    """Scatter bits of `idx` into the bit positions listed in `positions`."""
    return reduce(lambda acc, ip: acc | (((idx >> ip[0]) & 1) << ip[1]), enumerate(positions), 0)


def bisect_predicate(
    lo: float,
    hi: float,
    pred: Callable[[float], bool],
    iters: int = 80,
) -> float:
    """Functional bisection returning midpoint; keeps `(lo, mid)` when `pred(mid)` else `(mid, hi)`."""
    def _step(bounds: Tuple[float, float], _i: int) -> Tuple[float, float]:
        a_v, b_v = bounds
        mid = 0.5 * (a_v + b_v)
        return (a_v, mid) if pred(mid) else (mid, b_v)

    final_lo, final_hi = reduce(_step, range(iters), (lo, hi))
    return 0.5 * (final_lo + final_hi)


def trace_shortcut_word(
    x0: int,
    horizon_l: int,
    a_val: int = 3,
    c_val: int = 1,
) -> Tuple[int, ...]:
    """Trace up to `horizon_l` parity bits of `ShortcutMap(a_val, c_val)` starting at positive `x0`."""
    smap = ShortcutMap(a_val, c_val)

    def _step(state: Tuple[int, Tuple[int, ...], bool], _i: int) -> Tuple[int, Tuple[int, ...], bool]:
        x_cur, bits, alive = state
        if not alive or x_cur <= 0:
            return (x_cur, bits, False)
        bit = x_cur & 1
        x_nxt = smap.step(x_cur)
        return (x_nxt, bits + (bit,), x_nxt > 0)

    return reduce(_step, range(horizon_l), (int(x0), (), True))[1]


def enum_strict_ballot_words_wc(
    horizon_l: int,
) -> Tuple[Tuple[Tuple[int, ...], int, int], ...]:
    """Exact strict-ballot `C_L` enumeration returning `(bits, m_ones, word_c)` triples."""
    def _expand_step(
        cur: Tuple[Tuple[Tuple[int, ...], int, int], ...],
        t_idx: int,
    ) -> Tuple[Tuple[Tuple[int, ...], int, int], ...]:
        p2_next = 1 << (t_idx + 1)
        p2_step = 1 << t_idx

        def _kids(item: Tuple[Tuple[int, ...], int, int]) -> Tuple[Tuple[Tuple[int, ...], int, int], ...]:
            bs, m_v, wc = item
            out0 = ((bs + (0,), m_v, wc),) if (3 ** m_v) > p2_next else ()
            out1 = ((bs + (1,), m_v + 1, 3 * wc + p2_step),) if (3 ** (m_v + 1)) > p2_next else ()
            return out0 + out1

        return reduce(lambda acc, it: acc + _kids(it), cur, ())

    return reduce(_expand_step, range(horizon_l), (((), 0, 0),))


def z_addr_from_wc(word_c: int, m_cnt: int, c_val: int, mod2: int) -> int:
    """Return `2`-adic endpoint address `(-c_val * word_c * 3^{-m_cnt}) mod mod2`."""
    return (-c_val * word_c * pow(pow(3, m_cnt, mod2), -1, mod2)) % mod2


__all__ = (
    "Clause",
    "FloatRow",
    "FracRow",
    "HAS_SCIPY",
    "IntIneq",
    "MAP_SPECS_9",
    "SparseIntRow",
    "bisect_predicate",
    "bit_positions",
    "bit_widths_schedule",
    "cap_foil_horizon",
    "enum_strict_ballot_words_wc",
    "exact_strict_surv_count",
    "float_row_to_frac",
    "gcd_seq",
    "interval_separated",
    "odd_step_components",
    "pearson_corr",
    "pop2",
    "rows_to_csc",
    "scatter_bits",
    "sign_int",
    "to_frac_exact",
    "trace_shortcut_word",
    "v2_mod",
    "var_step_index",
    "vp_frac",
    "vp_int",
    "z_addr_from_wc",
)

# APAF Bioinformatics | overnight_common.py | Approved | 2026-12-23
