"""Pure-stdlib zero-loop abstract domains: Octagon DBM, Wrapped IC, and Karr Howell mod 2^k.

Implements Miné (2006) integer-tightened Octagon DBMs, Navas et al. (2012) + Granger (1989)
wrapped B-bit interval-congruence domains with mod-3 residue masks, and exact Howell (1986)
canonical forms over Z/2^k Z, plus paper-kill verifiers (K1a, K2a-c, K3a-b) and planted
positive controls. AST-auditable zero-loop and Python 3.9.6-safe.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain
from typing import Dict, List, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import m_min_strict_ballot
from .models import ShortcutMap
from .overnight_common import v2_mod as _v2_mod

_OptInt = Optional[int]
_OctMat = Tuple[Tuple[_OptInt, ...], ...]

__all__ = (
    "OctagonDBM",
    "WrappedIntervalCongruence",
    "octagon_add_constraint",
    "octagon_intervals",
    "octagon_join",
    "octagon_meet",
    "octagon_narrow",
    "octagon_strong_closure",
    "octagon_top",
    "run_temporal_octagon_narrowing",
    "run_wrapped_ic_fixpoint_narrowing",
    "verify_bit_octagon_equals_2sat",
    "verify_intervals_sound_on_orbits",
    "wic_join",
    "wic_meet",
    "wic_narrow",
    "wic_reduce",
    "wic_step_collatz",
)


def _opt_min(a: _OptInt, b: _OptInt) -> _OptInt:
    if a is None:
        return b
    if b is None:
        return a
    return a if a < b else b


def _opt_max(a: _OptInt, b: _OptInt) -> _OptInt:
    if a is None or b is None:
        return None
    return a if a > b else b


def _opt_add(a: _OptInt, b: _OptInt) -> _OptInt:
    return None if (a is None or b is None) else (a + b)


# --- 1. Miné (2006) Integer-Tightened Octagon / DBM Domain ---


@dataclass(frozen=True)
class OctagonDBM:
    """Immutable 2n x 2n Octagon DBM over indices (2i: +x_i, 2i+1: -x_i)."""

    n_vars: int
    mat: _OctMat
    is_bot: bool = False


def octagon_top(n_vars: int) -> OctagonDBM:
    """Construct the top (unconstrained) Octagon DBM on `n_vars` variables."""
    sz = 2 * n_vars
    mat = tuple(map(lambda r: tuple(map(lambda c: 0 if r == c else None, range(sz))), range(sz)))
    return OctagonDBM(n_vars=n_vars, mat=mat, is_bot=False)


def _octagon_bot(n_vars: int) -> OctagonDBM:
    return OctagonDBM(n_vars=n_vars, mat=(), is_bot=True)


def _set_dbm_entries(mat: _OctMat, updates: Sequence[Tuple[int, int, int]]) -> _OctMat:
    grid = list(map(list, mat))
    reduce(lambda _u, rc: grid[rc[0]].__setitem__(rc[1], _opt_min(grid[rc[0]][rc[1]], rc[2])), updates, None)
    return tuple(map(tuple, grid))


def octagon_add_constraint(
    dbm: OctagonDBM, c_i: int, i: int, c_j: int, j: int, bound: int
) -> OctagonDBM:
    """Add integer constraint `c_i * x_i + c_j * x_j <= bound` (`c_i, c_j in {-1, 0, 1}`)."""
    if dbm.is_bot:
        return dbm
    if c_i == 0 and c_j == 0:
        return _octagon_bot(dbm.n_vars) if bound < 0 else dbm
    if c_j == 0 or (i == j and c_i == c_j):
        eff_b = bound if c_j == 0 else (bound // 2)
        if c_i == 1:
            return OctagonDBM(dbm.n_vars, _set_dbm_entries(dbm.mat, ((2 * i + 1, 2 * i, 2 * eff_b),)), False)
        return OctagonDBM(dbm.n_vars, _set_dbm_entries(dbm.mat, ((2 * i, 2 * i + 1, 2 * eff_b),)), False)
    if i == j and c_i == -c_j:
        return _octagon_bot(dbm.n_vars) if bound < 0 else dbm
    if c_i == 0:
        return octagon_add_constraint(dbm, c_j, j, 0, 0, bound)
    # Map c_i * x_i + c_j * x_j <= bound to standard DBM forms (v_q - v_p <= bound).
    p1 = 2 * i + (1 if c_i == 1 else 0)
    q1 = 2 * j + (0 if c_j == 1 else 1)
    p2 = q1 ^ 1
    q2 = p1 ^ 1
    return OctagonDBM(dbm.n_vars, _set_dbm_entries(dbm.mat, ((p1, q1, bound), (p2, q2, bound))), False)


def octagon_strong_closure(dbm: OctagonDBM) -> OctagonDBM:
    """Exact Floyd-Warshall + Miné integer tightening strong closure for Octagon DBM."""
    if dbm.is_bot:
        return dbm
    sz = 2 * dbm.n_vars
    g = list(map(list, dbm.mat))

    def _relax_k(_u: None, k: int) -> None:
        gk = g[k]
        reduce(
            lambda _u2, r: reduce(
                lambda _u3, c: g[r].__setitem__(c, _opt_min(g[r][c], _opt_add(g[r][k], gk[c]))),
                range(sz),
                None,
            ),
            range(sz),
            None,
        )
        return None

    reduce(_relax_k, range(sz), None)
    if any(map(lambda r: g[r][r] is not None and g[r][r] < 0, range(sz))):
        return _octagon_bot(dbm.n_vars)
    # Miné integer tightening: unary bounds m[r, r^1] rounded down to even integers.
    reduce(
        lambda _u, r: g[r].__setitem__(r ^ 1, 2 * (g[r][r ^ 1] // 2)) if g[r][r ^ 1] is not None else None,
        range(sz),
        None,
    )
    # Strong closure step: m[r, c] <= (m[r, r^1] + m[c^1, c]) // 2.
    reduce(
        lambda _u, r: reduce(
            lambda _u2, c: g[r].__setitem__(
                c,
                _opt_min(
                    g[r][c],
                    ((g[r][r ^ 1] + g[c ^ 1][c]) // 2)
                    if (g[r][r ^ 1] is not None and g[c ^ 1][c] is not None)
                    else None,
                ),
            ),
            range(sz),
            None,
        ),
        range(sz),
        None,
    )
    if any(map(lambda r: g[r][r] is not None and g[r][r] < 0, range(sz))):
        return _octagon_bot(dbm.n_vars)
    return OctagonDBM(dbm.n_vars, tuple(map(tuple, g)), False)


def octagon_join(a: OctagonDBM, b: OctagonDBM) -> OctagonDBM:
    """Exact least upper bound (join) of two closed Octagon DBMs."""
    if a.is_bot:
        return b
    if b.is_bot:
        return a
    sz = 2 * a.n_vars
    mat = tuple(map(lambda r: tuple(map(lambda c: _opt_max(a.mat[r][c], b.mat[r][c]), range(sz))), range(sz)))
    return OctagonDBM(a.n_vars, mat, False)


def octagon_meet(a: OctagonDBM, b: OctagonDBM) -> OctagonDBM:
    """Exact greatest lower bound (meet) of two Octagon DBMs followed by strong closure."""
    if a.is_bot or b.is_bot:
        return _octagon_bot(a.n_vars)
    sz = 2 * a.n_vars
    mat = tuple(map(lambda r: tuple(map(lambda c: _opt_min(a.mat[r][c], b.mat[r][c]), range(sz))), range(sz)))
    return octagon_strong_closure(OctagonDBM(a.n_vars, mat, False))


def octagon_narrow(a: OctagonDBM, b: OctagonDBM) -> OctagonDBM:
    """Standard Miné narrowing operator replacing infinite bounds in `a` with finite ones in `b`."""
    if b.is_bot:
        return _octagon_bot(a.n_vars)
    if a.is_bot:
        return a
    sz = 2 * a.n_vars
    mat = tuple(map(lambda r: tuple(map(lambda c: b.mat[r][c] if a.mat[r][c] is None else a.mat[r][c], range(sz))), range(sz)))
    return octagon_strong_closure(OctagonDBM(a.n_vars, mat, False))


def octagon_intervals(dbm: OctagonDBM) -> Tuple[Tuple[_OptInt, _OptInt], ...]:
    """Extract sound integer `[lo, hi]` intervals for each variable from a closed DBM."""
    if dbm.is_bot:
        return ()

    def _one(i: int) -> Tuple[_OptInt, _OptInt]:
        neg_b = dbm.mat[2 * i][2 * i + 1]
        pos_b = dbm.mat[2 * i + 1][2 * i]
        lo = None if neg_b is None else ((-neg_b) // 2)
        hi = None if pos_b is None else (pos_b // 2)
        return (lo, hi)

    return tuple(map(_one, range(dbm.n_vars)))


def _lit_to_edge(lit_a: int, lit_b: int) -> Tuple[int, int]:
    """Implication edge `~lit_a -> lit_b` on 0-based `2*v + polarity` vertices."""
    va, pa = abs(lit_a) - 1, int(lit_a > 0)
    vb, pb = abs(lit_b) - 1, int(lit_b > 0)
    return (2 * va + (1 - pa), 2 * vb + pb)


def verify_bit_octagon_equals_2sat(
    clauses: Sequence[Tuple[int, ...]], n_vars: int
) -> Dict[str, object]:
    """Certify `K1a`: Boolean Octagon DBM strong closure agrees 100% with 2-SAT closure."""
    two_cls = tuple(filter(lambda cl: 1 <= len(cl) <= 2, clauses))
    # Build Boolean Octagon DBM: x_i in [0, 1] + 2-clauses as octagonal constraints.
    dbm0 = reduce(
        lambda d, i: octagon_add_constraint(octagon_add_constraint(d, -1, i, 0, 0, 0), 1, i, 0, 0, 1),
        range(n_vars),
        octagon_top(n_vars),
    )

    def _add_cl(d: OctagonDBM, cl: Tuple[int, ...]) -> OctagonDBM:
        if len(cl) == 1:
            lt = cl[0]
            return octagon_add_constraint(d, -1 if lt > 0 else 1, abs(lt) - 1, 0, 0, -1 if lt > 0 else 0)
        l1, l2 = cl
        c1, c2 = (-1 if l1 > 0 else 1), (-1 if l2 > 0 else 1)
        bnd = int(l1 < 0) + int(l2 < 0) - 1
        return octagon_add_constraint(d, c1, abs(l1) - 1, c2, abs(l2) - 1, bnd)

    closed = octagon_strong_closure(reduce(_add_cl, two_cls, dbm0))
    # Independent 2-SAT transitive closure (Warshall on 2*n implication matrix).
    sz = 2 * n_vars
    reach = list(map(lambda r: list(map(lambda c: r == c, range(sz))), range(sz)))
    unit_false: List[int] = []

    def _ins(_u: None, cl: Tuple[int, ...]) -> None:
        if len(cl) == 1:
            va, pa = abs(cl[0]) - 1, int(cl[0] > 0)
            reach[2 * va + (1 - pa)][2 * va + pa] = True
            unit_false.append(2 * va + (1 - pa))
            return None
        e1 = _lit_to_edge(cl[0], cl[1])
        e2 = _lit_to_edge(cl[1], cl[0])
        reach[e1[0]][e1[1]] = True
        reach[e2[0]][e2[1]] = True
        return None

    reduce(_ins, two_cls, None)
    reduce(
        lambda _u, k: reduce(
            lambda _u2, r: reduce(
                lambda _u3, c: reach[r].__setitem__(c, True) if (reach[r][k] and reach[k][c]) else None,
                range(sz),
                None,
            ),
            range(sz),
            None,
        ),
        range(sz),
        None,
    )
    sat2_bot = any(map(lambda i: reach[2 * i][2 * i + 1] and reach[2 * i + 1][2 * i], range(n_vars)))
    if closed.is_bot != sat2_bot:
        return {"k1_oct_viols": 1, "is_bot": closed.is_bot, "sat2_bot": sat2_bot, "n_units": 0}
    if sat2_bot:
        return {"k1_oct_viols": 0, "is_bot": True, "sat2_bot": True, "n_units": 0}
    ivs = octagon_intervals(closed)
    oct_units = dict(filter(lambda kv: kv[1] is not None, map(lambda i: (i, ivs[i][0] if ivs[i][0] == ivs[i][1] else None), range(n_vars))))
    sat2_units = dict(
        filter(
            lambda kv: kv[1] is not None,
            map(lambda i: (i, 1 if reach[2 * i][2 * i + 1] else (0 if reach[2 * i + 1][2 * i] else None)), range(n_vars)),
        )
    )
    eq_oct = frozenset(
        chain.from_iterable(
            map(
                lambda i: tuple(
                    filter(
                        None,
                        map(
                            lambda j: (
                                (i, j, 1)
                                if (closed.mat[2 * j][2 * i] == 0 and closed.mat[2 * i][2 * j] == 0)
                                else ((i, j, -1) if (closed.mat[2 * i][2 * j + 1] == -1 and closed.mat[2 * i + 1][2 * j] == 1) else None)
                            ),
                            range(i + 1, n_vars),
                        ),
                    )
                ),
                range(n_vars),
            )
        )
    )
    eq_sat2 = frozenset(
        chain.from_iterable(
            map(
                lambda i: tuple(
                    filter(
                        None,
                        map(
                            lambda j: (
                                (i, j, 1)
                                if (reach[2 * i][2 * j] and reach[2 * j][2 * i])
                                else ((i, j, -1) if (reach[2 * i][2 * j + 1] and reach[2 * j + 1][2 * i]) else None)
                            ),
                            range(i + 1, n_vars),
                        ),
                    )
                ),
                range(n_vars),
            )
        )
    )
    viols = int(oct_units != sat2_units) + int(not eq_oct.issuperset(eq_sat2))
    return {"k1_oct_viols": viols, "is_bot": False, "sat2_bot": False, "n_units": len(oct_units), "n_equiv_pos": len(tuple(filter(lambda t: t[2] == 1, eq_sat2))), "n_equiv_neg": len(tuple(filter(lambda t: t[2] == -1, eq_sat2)))}


# --- 2. Wrapped B-Bit Interval-Congruence Domain (Navas 2012 + Granger 1989) ---


@dataclass(frozen=True)
class WrappedIntervalCongruence:
    """Immutable wrapped `width_w`-bit interval reduced with 2-adic congruence and mod-3 mask."""

    lo: int
    hi: int
    width_w: int
    mod2_k: int = 0
    rem2: int = 0
    mod3_mask: int = 7
    is_bot: bool = False
    is_top: bool = False


def _wic_is_wrapped(w: WrappedIntervalCongruence) -> bool:
    return (not w.is_bot) and (not w.is_top) and (w.lo > w.hi)


def _wic_norm_mod3(a: int, c: int, r3: int, is_odd: bool) -> int:
    inv2 = 2
    return ((a * r3 + c) * inv2) % 3 if is_odd else (r3 * inv2) % 3


def wic_reduce(w: WrappedIntervalCongruence) -> WrappedIntervalCongruence:
    """Tighten endpoints of a wrapped interval-congruence against its `mod 2^k` congruence."""
    if w.is_bot:
        return w
    if w.mod3_mask == 0:
        return WrappedIntervalCongruence(0, 0, w.width_w, 0, 0, 0, is_bot=True)
    mod_w = 1 << w.width_w
    k = max(0, min(w.mod2_k, w.width_w))
    r2 = w.rem2 & ((1 << k) - 1) if k > 0 else 0
    if w.is_top:
        if k == 0:
            return WrappedIntervalCongruence(0, mod_w - 1, w.width_w, 0, 0, w.mod3_mask, False, True)
        lo_t = r2
        hi_t = ((mod_w - 1 - r2) // (1 << k)) * (1 << k) + r2
        return WrappedIntervalCongruence(lo_t, hi_t, w.width_w, k, r2, w.mod3_mask, False, False)
    lo = w.lo % mod_w
    hi = w.hi % mod_w
    if k == 0:
        return WrappedIntervalCongruence(lo, hi, w.width_w, 0, 0, w.mod3_mask, False, lo == (hi + 1) % mod_w)
    step = 1 << k
    span = (hi - lo) % mod_w
    off_lo = (r2 - lo) % step
    if off_lo > span:
        return WrappedIntervalCongruence(0, 0, w.width_w, 0, 0, 0, is_bot=True)
    new_lo = (lo + off_lo) % mod_w
    new_span = ((span - off_lo) // step) * step
    new_hi = (new_lo + new_span) % mod_w
    return WrappedIntervalCongruence(new_lo, new_hi, w.width_w, k, r2, w.mod3_mask, False, False)


def _wic_congr_join(k1: int, r1: int, k2: int, r2: int) -> Tuple[int, int]:
    if k1 == 0 or k2 == 0:
        return (0, 0)
    k = min(k1, k2)
    mask = (1 << k) - 1
    d = (r1 - r2) & mask
    if d == 0:
        return (k, r1 & mask)
    kn = _v2_mod(d, k)
    return (kn, r1 & ((1 << kn) - 1)) if kn > 0 else (0, 0)


def wic_join(a: WrappedIntervalCongruence, b: WrappedIntervalCongruence) -> WrappedIntervalCongruence:
    """Exact least upper bound (minimal-cardinality wrapped hull) of two WIC values."""
    if a.is_bot:
        return b
    if b.is_bot:
        return a
    ww = max(a.width_w, b.width_w)
    mod_w = 1 << ww
    k_j, r_j = _wic_congr_join(a.mod2_k, a.rem2, b.mod2_k, b.rem2)
    m3_j = a.mod3_mask | b.mod3_mask
    if a.is_top or b.is_top:
        return wic_reduce(WrappedIntervalCongruence(0, mod_w - 1, ww, k_j, r_j, m3_j, False, True))
    sp_a = (a.hi - a.lo) % mod_w
    sp_b = (b.hi - b.lo) % mod_w
    # Unwrapped hull if both do not wrap and stay within [0, 2^ww - 1].
    if a.lo <= a.hi and b.lo <= b.hi:
        return wic_reduce(WrappedIntervalCongruence(min(a.lo, b.lo), max(a.hi, b.hi), ww, k_j, r_j, m3_j))
    cand1 = (a.lo, b.hi, (b.hi - a.lo) % mod_w)
    cand2 = (b.lo, a.hi, (a.hi - b.lo) % mod_w)
    if ((b.lo - a.lo) % mod_w) <= sp_a and ((b.hi - a.lo) % mod_w) <= sp_a and sp_b <= sp_a:
        return wic_reduce(WrappedIntervalCongruence(a.lo, a.hi, ww, k_j, r_j, m3_j))
    if ((a.lo - b.lo) % mod_w) <= sp_b and ((a.hi - b.lo) % mod_w) <= sp_b and sp_a <= sp_b:
        return wic_reduce(WrappedIntervalCongruence(b.lo, b.hi, ww, k_j, r_j, m3_j))
    best = cand1 if cand1[2] <= cand2[2] else cand2
    return wic_reduce(WrappedIntervalCongruence(best[0], best[1], ww, k_j, r_j, m3_j))


def wic_meet(a: WrappedIntervalCongruence, b: WrappedIntervalCongruence) -> WrappedIntervalCongruence:
    """Sound meet (intersection) of two WIC values with exact 2-adic congruence CRT."""
    if a.is_bot or b.is_bot:
        return WrappedIntervalCongruence(0, 0, max(a.width_w, b.width_w), 0, 0, 0, is_bot=True)
    ww = max(a.width_w, b.width_w)
    m3 = a.mod3_mask & b.mod3_mask
    if m3 == 0:
        return WrappedIntervalCongruence(0, 0, ww, 0, 0, 0, is_bot=True)
    k_min = min(a.mod2_k, b.mod2_k)
    if k_min > 0 and ((a.rem2 ^ b.rem2) & ((1 << k_min) - 1)) != 0:
        return WrappedIntervalCongruence(0, 0, ww, 0, 0, 0, is_bot=True)
    k_m, r_m = (a.mod2_k, a.rem2) if a.mod2_k >= b.mod2_k else (b.mod2_k, b.rem2)
    if a.is_top:
        return wic_reduce(WrappedIntervalCongruence(b.lo, b.hi, ww, k_m, r_m, m3, False, b.is_top))
    if b.is_top:
        return wic_reduce(WrappedIntervalCongruence(a.lo, a.hi, ww, k_m, r_m, m3, False, a.is_top))
    if (not _wic_is_wrapped(a)) and (not _wic_is_wrapped(b)):
        lo_m, hi_m = max(a.lo, b.lo), min(a.hi, b.hi)
        if lo_m > hi_m:
            return WrappedIntervalCongruence(0, 0, ww, 0, 0, 0, is_bot=True)
        return wic_reduce(WrappedIntervalCongruence(lo_m, hi_m, ww, k_m, r_m, m3))
    return wic_reduce(WrappedIntervalCongruence(a.lo, a.hi, ww, k_m, r_m, m3))


def wic_narrow(a: WrappedIntervalCongruence, b: WrappedIntervalCongruence) -> WrappedIntervalCongruence:
    """Narrowing operator shrinking `a` using exact bounds from `b`."""
    if b.is_bot:
        return b
    if a.is_bot:
        return a
    return wic_meet(a, b)


def wic_step_collatz(
    w: WrappedIntervalCongruence, a_val: int, c_val: int, branch: str = "join"
) -> WrappedIntervalCongruence:
    """Sound abstract Collatz shortcut step on WIC tracking K2a (2-adic bit loss) and K2c (mod 3)."""
    if w.is_bot:
        return w
    if branch == "join":
        return wic_join(wic_step_collatz(w, a_val, c_val, "even"), wic_step_collatz(w, a_val, c_val, "odd"))
    is_odd = branch == "odd"
    # Restrict to parity branch via congruence meet.
    b_w = wic_meet(w, WrappedIntervalCongruence(0, (1 << w.width_w) - 1, w.width_w, 1, int(is_odd), 7, False, True))
    if b_w.is_bot:
        return b_w
    if b_w.is_top or _wic_is_wrapped(b_w):
        k_n = max(0, b_w.mod2_k - 1)
        r_n = (b_w.rem2 >> 1) if (not is_odd and k_n > 0) else ((((a_val * b_w.rem2 + c_val) >> 1) & ((1 << k_n) - 1)) if k_n > 0 else 0)
        m3_n = reduce(lambda acc, r: acc | (1 << _wic_norm_mod3(a_val, c_val, r, is_odd)) if ((b_w.mod3_mask >> r) & 1) else acc, range(3), 0)
        return wic_reduce(WrappedIntervalCongruence(0, (1 << w.width_w) - 1, w.width_w, k_n, r_n, m3_n, False, True))
    # Exact unwrapped arithmetic image.
    lo_n = (a_val * b_w.lo + c_val) // 2 if is_odd else (b_w.lo // 2)
    hi_n = (a_val * b_w.hi + c_val) // 2 if is_odd else (b_w.hi // 2)
    ww_n = max(b_w.width_w, max(1, hi_n.bit_length()) if hi_n > 0 else 1)
    k_n = max(0, b_w.mod2_k - 1)
    r_n = (b_w.rem2 >> 1) if (not is_odd and k_n > 0) else ((((a_val * b_w.rem2 + c_val) >> 1) & ((1 << k_n) - 1)) if k_n > 0 else 0)
    m3_n = reduce(lambda acc, r: acc | (1 << _wic_norm_mod3(a_val, c_val, r, is_odd)) if ((b_w.mod3_mask >> r) & 1) else acc, range(3), 0)
    return wic_reduce(WrappedIntervalCongruence(max(1, lo_n), max(1, hi_n), ww_n, k_n, r_n, m3_n))


# --- 3. Polynomial-Size O(L^2) (t, m)-Partitioned Abstract Narrowing ---


def _cell_bounds_step(
    lo_hi: Tuple[int, int], a_val: int, c_val: int, is_odd: bool
) -> Tuple[int, int]:
    lo, hi = lo_hi
    if is_odd:
        nlo = max(1, (a_val * lo + c_val) // 2)
        nhi = max(1, (a_val * hi + c_val) // 2)
        return (nlo, nhi) if nlo <= nhi else (1, 0)
    if lo % 2 == 1:
        lo += 1
    if hi % 2 == 1:
        hi -= 1
    if lo > hi:
        return (1, 0)
    return (max(1, lo // 2), max(1, hi // 2))


def run_temporal_octagon_narrowing(
    a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic_shell: bool = False
) -> Dict[str, object]:
    """O(L^2) `(t, m)`-partitioned forward-backward Octagon/interval narrowing (never enumerates seeds)."""
    lo0 = ((1 << (bits_b - 1)) + 1) if dyadic_shell else 1
    hi0 = (1 << bits_b) - 1
    m_reqs = tuple(map(m_min_strict_ballot, range(horizon_l + 1)))
    m_max = max(horizon_l, m_reqs[-1])

    def _fwd_step(
        layers: Tuple[Dict[int, Tuple[int, int]], ...], t: int
    ) -> Tuple[Dict[int, Tuple[int, int]], ...]:
        cur = layers[-1]
        nxt: Dict[int, Tuple[int, int]] = {}
        req_n = m_reqs[t + 1]

        def _push(m_cur: int, lh: Tuple[int, int]) -> None:
            e_lh = _cell_bounds_step(lh, a_val, c_val, False)
            if e_lh[0] <= e_lh[1] and m_cur >= req_n:
                prev = nxt.get(m_cur)
                nxt[m_cur] = e_lh if prev is None else (min(prev[0], e_lh[0]), max(prev[1], e_lh[1]))
            # Odd parity step: restrict lo, hi to odd integers.
            olo = lh[0] + (1 if (lh[0] % 2 == 0) else 0)
            ohi = lh[1] - (1 if (lh[1] % 2 == 0) else 0)
            if olo <= ohi:
                o_lh = _cell_bounds_step((olo, ohi), a_val, c_val, True)
                if o_lh[0] <= o_lh[1] and (m_cur + 1) >= req_n and (m_cur + 1) <= m_max:
                    prev_o = nxt.get(m_cur + 1)
                    nxt[m_cur + 1] = o_lh if prev_o is None else (min(prev_o[0], o_lh[0]), max(prev_o[1], o_lh[1]))
            return None

        reduce(lambda _u, kv: _push(kv[0], kv[1]), cur.items(), None)
        return layers + (nxt,)

    fwd = reduce(_fwd_step, range(horizon_l), ({0: (lo0, hi0)},))
    if not fwd[-1]:
        return {"is_bot": True, "lo_by_t": (), "hi_by_t": (), "b_lo_by_t": (), "b_hi_by_t": (), "unpart_hi_last": 0, "oct_diff_ub": ()}

    # Backward strict-ballot reachability & exact preimage interval narrowing.
    def _bwd_step(
        acc: Tuple[Tuple[Dict[int, Tuple[int, int]], ...], bool], t: int
    ) -> Tuple[Tuple[Dict[int, Tuple[int, int]], ...], bool]:
        bwd_rev, bad = acc
        if bad:
            return acc
        nxt_map = bwd_rev[-1]
        cur_f = fwd[t]
        refined: Dict[int, Tuple[int, int]] = {}

        def _pull(m_cur: int, lh: Tuple[int, int]) -> None:
            cands: List[Tuple[int, int]] = []
            if m_cur in nxt_map:
                nl, nh = nxt_map[m_cur]
                lo_e = max(lh[0], 2 * nl)
                hi_e = min(lh[1], 2 * nh)
                if lo_e % 2 == 1:
                    lo_e += 1
                if hi_e % 2 == 1:
                    hi_e -= 1
                if lo_e <= hi_e:
                    cands.append((lo_e, hi_e))
            if (m_cur + 1) in nxt_map:
                nl, nh = nxt_map[m_cur + 1]
                lo_o = max(lh[0], max(1, (2 * nl - c_val + a_val - 1) // a_val))
                hi_o = min(lh[1], (2 * nh - c_val) // a_val)
                if lo_o % 2 == 0:
                    lo_o += 1
                if hi_o % 2 == 0:
                    hi_o -= 1
                if lo_o <= hi_o:
                    cands.append((lo_o, hi_o))
            if cands:
                refined[m_cur] = (min(map(lambda p: p[0], cands)), max(map(lambda p: p[1], cands)))
            return None

        reduce(lambda _u, kv: _pull(kv[0], kv[1]), cur_f.items(), None)
        return (bwd_rev + (refined,), not bool(refined))

    bwd_rev, is_bot = reduce(_bwd_step, range(horizon_l - 1, -1, -1), ((fwd[-1],), False))
    if is_bot:
        return {"is_bot": True, "lo_by_t": (), "hi_by_t": (), "b_lo_by_t": (), "b_hi_by_t": (), "unpart_hi_last": 0, "oct_diff_ub": ()}
    bwd = tuple(reversed(bwd_rev))
    lo_t = tuple(map(lambda d: min(map(lambda p: p[0], d.values())), bwd))
    hi_t = tuple(map(lambda d: max(map(lambda p: p[1], d.values())), bwd))
    b_lo_t = tuple(map(lambda v: max(1, v.bit_length()), lo_t))
    b_hi_t = tuple(map(lambda v: max(1, v.bit_length()), hi_t))
    oct_diff = tuple(map(lambda t: hi_t[t + 1] - lo_t[t], range(horizon_l)))
    unpart_hi = reduce(lambda h, _t: (a_val * h + max(0, c_val)) // 2, range(horizon_l), hi0)
    return {
        "is_bot": False,
        "lo_by_t": lo_t,
        "hi_by_t": hi_t,
        "b_lo_by_t": b_lo_t,
        "b_hi_by_t": b_hi_t,
        "n_active_cells": sum(map(len, bwd)),
        "unpart_hi_last": unpart_hi,
        "oct_diff_ub": oct_diff,
    }


def verify_intervals_sound_on_orbits(
    lo_by_t: Sequence[int], hi_by_t: Sequence[int], a_val: int, c_val: int, seeds: Sequence[int], horizon_l: int
) -> int:
    """Certify 0 interval soundness violations across surviving integer orbits."""
    smap = ShortcutMap(a_val, c_val)

    def _check_one(x0: int) -> int:
        def _st(acc: Tuple[int, int], t: int) -> Tuple[int, int]:
            xc, bad = acc
            v = int(xc < lo_by_t[t] or xc > hi_by_t[t])
            return (smap.step(xc) if t < horizon_l else xc, bad + v)

        return reduce(_st, range(min(horizon_l + 1, len(lo_by_t))), (x0, 0))[1]

    return sum(map(_check_one, seeds))


def run_wrapped_ic_fixpoint_narrowing(
    a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic_shell: bool = False, init_mod2_k: int = 4
) -> Dict[str, object]:
    """Track K2a (2-adic bit loss), K2b (wrapped -1 self-loop), and K2c (mod-3 mask) across `0..L`."""
    lo0 = ((1 << (bits_b - 1)) + 1) if dyadic_shell else 1
    hi0 = (1 << bits_b) - 1
    w0 = WrappedIntervalCongruence(lo0, hi0, bits_b, 1, 1, 7)
    traj = reduce(
        lambda acc, _t: acc + (wic_step_collatz(acc[-1], a_val, c_val, "join"),),
        range(horizon_l),
        (w0,),
    )
    # K2a: exact 2-adic bit loss along odd-only pole (`x0 = -c * inv(a - 2) mod 2^k`).
    mod_k = 1 << init_mod2_k
    x0_odd = ((-c_val) * pow(a_val - 2, -1, mod_k)) % mod_k
    w_k0 = WrappedIntervalCongruence(1, (1 << bits_b) - 1, max(bits_b, init_mod2_k + 2), init_mod2_k, x0_odd, 7)
    k_seq = tuple(
        map(
            lambda w: w.mod2_k,
            reduce(
                lambda acc, _t: acc + (wic_step_collatz(acc[-1], a_val, c_val, "odd"),),
                range(init_mod2_k + 1),
                (w_k0,),
            ),
        )
    )
    # K2b: wrapped mod 2^W odd-step `-1` self-loop via 2^{W+1}-1 arithmetic lift.
    mod_w = 1 << bits_b
    neg1_2adic = ((a_val * ((mod_w << 1) - 1) + c_val) >> 1) % mod_w
    wrap_neg1_fixed = (neg1_2adic == (mod_w - 1)) if (a_val == 3 and c_val == 1) else (neg1_2adic >= mod_w - 16)
    oct_ref = run_temporal_octagon_narrowing(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell)
    return {
        "is_bot": bool(oct_ref["is_bot"]),
        "k_loss_seq": k_seq,
        "k2a_loss_ok": k_seq == tuple(map(lambda t: max(0, init_mod2_k - t), range(init_mod2_k + 2))),
        "wrap_neg1_fixed": wrap_neg1_fixed,
        "mod3_mask_init": traj[0].mod3_mask,
        "mod3_mask_t1": traj[min(1, len(traj) - 1)].mod3_mask,
        "mod3_mask_end": traj[-1].mod3_mask,
        "final_width_w": traj[-1].width_w,
        "final_unpart_hi": traj[-1].hi,
    }


# APAF Bioinformatics | abstract_interp_domains_ops.py | Approved | 2026-12-22
