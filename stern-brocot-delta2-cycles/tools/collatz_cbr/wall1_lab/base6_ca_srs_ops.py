"""Pure-functional primitives for Kari base-6 CA, Collatz SRS natural/Arctic matrices, and Myhill-Nerode DFA.

Strict engineering discipline: zero imperative loops (`for`/`while`), zero nested or
multi-clause comprehensions, Python `3.9.6`-safe, optional `numpy`/`scipy`/`sympy` guards.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain, groupby, takewhile
import math
import random
from typing import Dict, List, Optional, Sequence, Tuple

from .models import ShortcutMap

try:
    import numpy as _np  # type: ignore[import-not-found]
    HAS_NUMPY: bool = True
except ImportError:  # pragma: no cover
    _np = None  # type: ignore[assignment]
    HAS_NUMPY = False

try:
    from scipy.optimize import linprog as _linprog  # type: ignore[import-not-found]
    HAS_SCIPY: bool = True
except ImportError:  # pragma: no cover
    _linprog = None  # type: ignore[assignment]
    HAS_SCIPY = False

try:
    import sympy as _sp  # type: ignore[import-not-found]
    HAS_SYMPY: bool = True
except ImportError:  # pragma: no cover
    _sp = None  # type: ignore[assignment]
    HAS_SYMPY = False

ARCTIC_NEG_INF: int = -(10 ** 9)
_IntMat = Tuple[Tuple[int, ...], ...]

__all__ = (
    "ARCTIC_NEG_INF", "HAS_NUMPY", "HAS_SCIPY", "HAS_SYMPY", "SrsRule",
    "arctic_add", "arctic_identity", "arctic_mat_mul", "arctic_mul", "arctic_word_mat",
    "base6_ca_step_pm1", "base6_carry_cascade_length", "base6_lsb_to_int", "base6_width_for_bits",
    "build_collatz_base2_srs", "build_collatz_base6_srs", "encode_int_srs_word",
    "int_to_base_lsb", "int_to_base6_lsb", "int_to_base6_msb", "minimize_fixed_length_dfa",
    "nat_identity", "nat_mat_mul", "nat_word_mat", "simulate_srs_one_shortcut_step",
    "solve_dim1_additive_lp_with_farkas", "solve_nat_or_arctic_interpretation",
    "verify_arctic_matrix_interpretation", "verify_base6_ca_laws",
    "verify_binary_msb_reflection_iso", "verify_dfa_accepts_exact",
    "verify_nat_matrix_interpretation", "verify_srs_simulation",
)


@dataclass(frozen=True)
class SrsRule:
    """Immutable string-rewriting rule `lhs -> rhs`."""

    name: str
    lhs: Tuple[str, ...]
    rhs: Tuple[str, ...]
    tag: str = "core"


# ---------------------------------------------------------------------------
# 1. Base-k / Base-6 Representation & Kari Radius-1 Cellular Automaton
# ---------------------------------------------------------------------------

def int_to_base_lsb(n: int, base: int, min_len: int = 1) -> Tuple[int, ...]:
    """Return exact LSB-first digits of non-negative integer `n` in `base >= 2`."""
    if n < 0 or base < 2:
        raise ValueError(f"Expected n >= 0 and base >= 2, got n={n}, base={base}")
    if n == 0:
        return (0,) * max(1, min_len)
    max_steps = int(math.log(n, base)) + 4
    vals = tuple(
        takewhile(
            lambda x: x > 0,
            reduce(lambda acc, _i: acc + ((acc[-1] // base,) if acc[-1] > 0 else (0,)), range(max_steps), (n,)),
        )
    )
    digits = tuple(map(lambda x: x % base, vals))
    return digits + ((0,) * max(0, min_len - len(digits)))


def int_to_base6_lsb(n: int, min_len: int = 1) -> Tuple[int, ...]:
    """Return exact LSB-first base-6 digits of non-negative integer `n`."""
    return int_to_base_lsb(n, 6, min_len=min_len)


def base6_lsb_to_int(digits: Sequence[int]) -> int:
    """Evaluate LSB-first base-6 digit tuple as an exact Python `int`."""
    return reduce(lambda acc, d: acc * 6 + d, reversed(digits), 0)


def base6_width_for_bits(bits: int) -> int:
    """Return exact fixed base-6 width sufficient to represent all `n < 2^bits`."""
    return len(int_to_base_lsb((1 << bits) - 1, 6, min_len=1))


def int_to_base6_msb(n: int, width: int) -> Tuple[int, ...]:
    """Return fixed-width MSB-first base-6 digits of `n` (zero-padded on the left)."""
    return tuple(reversed(int_to_base_lsb(n, 6, min_len=width)))


def _trim_lsb_zeros(digits: Tuple[int, ...]) -> Tuple[int, ...]:
    idx_rev = tuple(takewhile(lambda idx: digits[idx] == 0, range(len(digits) - 1, 0, -1)))
    end = len(digits) - len(idx_rev)
    return digits[:end] if end >= 1 else (0,)


def base6_ca_step_pm1(digits_lsb: Sequence[int], c: int) -> Tuple[int, ...]:
    """Execute one exact Kari radius-1 base-6 CA shortcut step for `3x + c`, `c in {+1, -1}`."""
    if c not in (1, -1):
        raise ValueError(f"Kari radius-1 rule requires c in {{1, -1}}, got {c}")
    a = tuple(digits_lsb) if digits_lsb else (0,)
    n_dig = len(a)
    if a[0] % 2 == 0:
        return _trim_lsb_zeros(tuple(map(lambda k: (a[k] // 2) + 3 * ((a[k + 1] % 2) if k + 1 < n_dig else 0), range(n_dig))))
    b0 = 4 if c == 1 else 2
    b_mid = tuple(map(lambda k: 3 * (a[k] % 2) + (a[k - 1] // 2), range(1, n_dig)))
    b = (b0,) + b_mid + (a[n_dig - 1] // 2,)
    nb = len(b)
    return _trim_lsb_zeros(tuple(map(lambda k: (b[k] // 2) + 3 * ((b[k + 1] % 2) if k + 1 < nb else 0), range(nb))))


def base6_carry_cascade_length(n: int, a: int, c: int) -> int:
    """Return max consecutive carry-dependent digit chain computing `a * n + c` in base 6 (odd `n`)."""
    if n <= 0 or n % 2 == 0:
        return 0
    digits = int_to_base_lsb(n, 6, min_len=1) + (0, 0)

    def _step(st: Tuple[int, int, int], d_k: int) -> Tuple[int, int, int]:
        c_in, cur, best = st
        c_out = (a * d_k + c_in) // 6
        if c_out != (a * d_k) // 6:
            nxt = cur + 1
            return (c_out, nxt, max(best, nxt))
        return (c_out, 0, best)

    return reduce(_step, digits, (c, 0, 0))[2]


def verify_base6_ca_laws(max_x: int = 500) -> Dict[str, int]:
    """Verify exact equivalence of `base6_ca_step_pm1` with `ShortcutMap(3, c).step(x)`."""
    def _chk(c: int) -> Tuple[int, int]:
        smap = ShortcutMap(3, c)
        errs = sum(map(lambda x: 0 if base6_lsb_to_int(base6_ca_step_pm1(int_to_base6_lsb(x), c)) == smap.step(x) else 1, range(1, max_x + 1)))
        cdep = sum(map(lambda x: 1 if base6_carry_cascade_length(x, 3, c) > 0 else 0, range(1, max_x + 1)))
        return (errs, cdep)

    vp, cp = _chk(1)
    vn, cn = _chk(-1)
    return {"max_x": max_x, "pos_viols": vp, "neg_viols": vn, "pos_carry_dep_hits": cp, "neg_carry_dep_hits": cn, "exact_viols": vp + vn}


# ---------------------------------------------------------------------------
# 2. Zantema-Style Base-2 & Kari Base-6 String-Rewriting Systems (SRS)
# ---------------------------------------------------------------------------

def _msb_tokens(n: int, base: int) -> Tuple[str, ...]:
    return tuple(map(str, reversed(int_to_base_lsb(n, base, min_len=1))))


def encode_int_srs_word(n: int, base: int) -> Tuple[str, ...]:
    """Encode positive integer `n` as `('L',) + msb_digits + ('R',)`."""
    return ("L",) + _msb_tokens(n, base) + ("R",)


def _reachable_base2_carries(a: int, c: int) -> Tuple[int, ...]:
    init_c = (a * 1 + c) // 2
    if init_c < 0:
        raise ValueError(f"Expected non-negative initial carry for ({a}, {c}), got {init_c}")

    def _expand(seen: Tuple[int, ...], _i: int) -> Tuple[int, ...]:
        nxt = set(seen)
        nxt.update(chain.from_iterable(map(lambda k: (k // 2, (a + k) // 2), seen)))
        return tuple(sorted(nxt))

    return reduce(_expand, range(6), (init_c,))


def build_collatz_base2_srs(a: int = 3, c: int = 1, halt_at_one: bool = True) -> Tuple[SrsRule, ...]:
    """Build exact Zantema-style base-2 SRS for shortcut map `T_{a,c}(x)` (halting at `1` if requested)."""
    carries = _reachable_base2_carries(a, c)
    init_tok = f"C{(a + c) // 2}"
    strip_r = (SrsRule("strip_0", ("L", "0"), ("L",), tag="strip"),)
    even_r = (SrsRule("even_0", ("0", "R"), ("R",), tag="even"),)
    odd_r: Tuple[SrsRule, ...] = (
        (SrsRule("odd_01", ("0", "1", "R"), ("0", init_tok, "Rs"), tag="odd_start"), SrsRule("odd_11", ("1", "1", "R"), ("1", init_tok, "Rs"), tag="odd_start"))
        if halt_at_one
        else (SrsRule("odd_1", ("1", "R"), (init_tok, "Rs"), tag="odd_start"),)
    )
    carry_r = tuple(
        chain.from_iterable(
            map(
                lambda k: tuple(map(lambda b: SrsRule(f"carry_{b}_C{k}", (str(b), f"C{k}"), (f"C{(a * b + k) // 2}", str((a * b + k) % 2)), tag="carry"), (0, 1))),
                carries,
            )
        )
    )
    bnd_r = tuple(map(lambda k: SrsRule(f"bnd_C{k}", ("L", f"C{k}"), ("L", "D") if k == 0 else ("L",) + _msb_tokens(k, 2) + ("D",), tag="boundary"), carries))
    done_r = (SrsRule("done_0", ("D", "0"), ("0", "D"), tag="done"), SrsRule("done_1", ("D", "1"), ("1", "D"), tag="done"), SrsRule("done_end", ("D", "Rs"), ("R",), tag="done"))
    return strip_r + even_r + odd_r + carry_r + bnd_r + done_r


def build_collatz_base6_srs(c: int = 1, halt_at_one: bool = True) -> Tuple[SrsRule, ...]:
    """Build exact Kari base-6 radius-1 SRS for shortcut map `3x + c`, `c in {+1, -1}`."""
    if c not in (1, -1):
        raise ValueError(f"Base-6 Kari SRS supports c in {{1, -1}}, got {c}")
    b0 = "4" if c == 1 else "2"
    digits = ("0", "1", "2", "3", "4", "5")
    strip_r = (SrsRule("b6_strip0", ("L", "0"), ("L",), tag="strip"),)
    even_s = tuple(map(lambda d: SrsRule(f"b6_even_{d}", (d, "R"), ("E", d, "Rh"), tag="even_start"), ("0", "2", "4")))
    even_p = tuple(map(lambda d: SrsRule(f"b6_epass_{d}", (d, "E"), ("E", d), tag="even_pass"), digits))
    even_b = (SrsRule("b6_ebnd", ("L", "E"), ("L", "H0"), tag="boundary"),)
    if halt_at_one:
        odd_s = tuple(map(lambda d: SrsRule(f"b6_odd_{d}", (d, "R"), (f"C{int(d) // 2}", b0, "Rh"), tag="odd_start"), ("3", "5"))) + tuple(
            map(lambda p: SrsRule(f"b6_odd_{p}_1", (p, "1", "R"), (p, "C0", b0, "Rh"), tag="odd_start"), digits)
        )
    else:
        odd_s = tuple(map(lambda d: SrsRule(f"b6_odd_{d}", (d, "R"), (f"C{int(d) // 2}", b0, "Rh"), tag="odd_start"), ("1", "3", "5")))
    carry_r = tuple(
        chain.from_iterable(
            map(
                lambda k: tuple(map(lambda d: SrsRule(f"b6_c{k}_{d}", (d, f"C{k}"), (f"C{int(d) // 2}", str(3 * (int(d) % 2) + k)), tag="carry"), digits)),
                (0, 1, 2),
            )
        )
    )
    carry_b = tuple(map(lambda k: SrsRule(f"b6_cbnd_{k}", ("L", f"C{k}"), ("L", "H0") if k == 0 else ("L", "H0", str(k)), tag="boundary"), (0, 1, 2)))
    halve_r = tuple(
        chain.from_iterable(
            map(
                lambda r: tuple(map(lambda d: SrsRule(f"b6_h{r}_{d}", (f"H{r}", d), (str(3 * r + int(d) // 2), f"H{int(d) % 2}"), tag="halve"), digits)),
                (0, 1),
            )
        )
    )
    return strip_r + even_s + even_p + even_b + odd_s + carry_r + carry_b + halve_r + (SrsRule("b6_hend", ("H0", "Rh"), ("R",), tag="boundary"),)


def _first_rule_match(word: Tuple[str, ...], rules: Sequence[SrsRule]) -> Optional[Tuple[int, SrsRule]]:
    def _find_pos(rule: SrsRule) -> Optional[int]:
        ll = len(rule.lhs)
        if ll > len(word):
            return None
        ms = tuple(filter(lambda i: word[i:i + ll] == rule.lhs, range(len(word) - ll + 1)))
        return ms[0] if ms else None

    hits = tuple(filter(lambda p: p[0] is not None, map(lambda r: (_find_pos(r), r), rules)))
    return (hits[0][0], hits[0][1]) if hits and hits[0][0] is not None else None


def _apply_one_srs_step(word: Tuple[str, ...], rules: Sequence[SrsRule]) -> Optional[Tuple[str, ...]]:
    hit = _first_rule_match(word, rules)
    return None if hit is None else (word[:hit[0]] + hit[1].rhs + word[hit[0] + len(hit[1].lhs):])


def _is_canonical_word(word: Tuple[str, ...], valid: frozenset) -> bool:
    return len(word) >= 3 and word[0] == "L" and word[-1] == "R" and word[1] != "0" and all(map(lambda t: t in valid, word[1:-1]))


def simulate_srs_one_shortcut_step(word: Tuple[str, ...], rules: Sequence[SrsRule], base: int, max_steps: int = 250) -> Tuple[Tuple[str, ...], int, bool]:
    """Run SRS rewrites from a canonical word until the next canonical word (or halt)."""
    valid = frozenset(map(str, range(base)))

    def _iter(st: Tuple[Tuple[str, ...], int, bool], _i: int) -> Tuple[Tuple[str, ...], int, bool]:
        cur, cnt, done = st
        if done:
            return st
        nxt = _apply_one_srs_step(cur, rules)
        if nxt is None:
            return (cur, cnt, True)
        return (nxt, cnt + 1, _is_canonical_word(nxt, valid))

    return reduce(_iter, range(max_steps), (word, 0, False))


def verify_srs_simulation(rules: Sequence[SrsRule], a: int, c: int, base: int, max_x: int = 500, halt_at_one: bool = True) -> Dict[str, int]:
    """Verify SRS matches `ShortcutMap(a, c).step(x)` on all `x in [start, max_x]`."""
    smap = ShortcutMap(a, c)
    start_x = 2 if halt_at_one else 1

    def _chk(x: int) -> int:
        out_w, _cnt, done = simulate_srs_one_shortcut_step(encode_int_srs_word(x, base), rules, base=base)
        return 0 if (done and out_w == encode_int_srs_word(smap.step(x), base)) else 1

    viols = sum(map(_chk, range(start_x, max_x + 1)))
    hv = 0 if (not halt_at_one or _apply_one_srs_step(encode_int_srs_word(1, base), rules) is None) else 1
    return {"base": base, "a": a, "c": c, "n_rules": len(rules), "n_checked": max_x - start_x + 1, "step_viols": viols, "halt_at_one_viol": hv, "exact_viols": viols + hv}


# ---------------------------------------------------------------------------
# 3. Exact Natural & Arctic (Max-Plus) Matrix Semiring Algebra & Verifiers
# ---------------------------------------------------------------------------

def nat_mat_mul(a: _IntMat, b: _IntMat) -> _IntMat:
    """Exact natural-number matrix multiplication."""
    d = len(a)
    return tuple(map(lambda i: tuple(map(lambda j: sum(map(lambda k: a[i][k] * b[k][j], range(d))), range(d))), range(d)))


def nat_identity(dim: int) -> _IntMat:
    """Return `dim x dim` natural identity matrix."""
    return tuple(map(lambda i: tuple(map(lambda j: 1 if i == j else 0, range(dim))), range(dim)))


def nat_word_mat(word: Sequence[str], mats: Dict[str, _IntMat], dim: int) -> _IntMat:
    """Evaluate product of natural matrices along `word`."""
    return reduce(lambda acc, tok: nat_mat_mul(acc, mats[tok]), word, nat_identity(dim))


def arctic_add(x: int, y: int) -> int:
    """Exact Arctic semiring sum (`max`)."""
    return x if x >= y else y


def arctic_mul(x: int, y: int) -> int:
    """Exact Arctic semiring product (`+` with absorbing `ARCTIC_NEG_INF`)."""
    return ARCTIC_NEG_INF if (x <= ARCTIC_NEG_INF or y <= ARCTIC_NEG_INF) else (x + y)


def arctic_mat_mul(a: _IntMat, b: _IntMat) -> _IntMat:
    """Exact Arctic (max-plus) matrix multiplication."""
    d = len(a)
    return tuple(map(lambda i: tuple(map(lambda j: reduce(arctic_add, map(lambda k: arctic_mul(a[i][k], b[k][j]), range(d)), ARCTIC_NEG_INF), range(d))), range(d)))


def arctic_identity(dim: int) -> _IntMat:
    """Return `dim x dim` Arctic identity matrix (`0` on diagonal, `-inf` off-diagonal)."""
    return tuple(map(lambda i: tuple(map(lambda j: 0 if i == j else ARCTIC_NEG_INF, range(dim))), range(dim)))


def arctic_word_mat(word: Sequence[str], mats: Dict[str, _IntMat], dim: int) -> _IntMat:
    """Evaluate Arctic matrix product along `word`."""
    return reduce(lambda acc, tok: arctic_mat_mul(acc, mats[tok]), word, arctic_identity(dim))


def _nat_strict_ok(ml: _IntMat, mr: _IntMat, dim: int, br_all_pos: bool) -> bool:
    return (ml[0][0] > mr[0][0]) or (dim >= 2 and br_all_pos and ml[0][dim - 1] > mr[0][dim - 1])


def verify_nat_matrix_interpretation(rules: Sequence[SrsRule], mats: Dict[str, _IntMat], strict_indices: Sequence[int]) -> Dict[str, object]:
    """Exact integer verifier for a natural matrix interpretation (strict on `(0,0)` or `(0,dim-1)`)."""
    if not mats:
        return {"valid": False, "exact_viols": 1, "strict_ok": 0}
    dim = len(next(iter(mats.values())))
    nn_v = sum(map(lambda m: sum(map(lambda row: sum(map(lambda v: 0 if v >= 0 else 1, row)), m)), mats.values()))
    tl_v = sum(map(lambda m: 0 if m[0][0] >= 1 else 1, mats.values()))
    br_ok = all(map(lambda m: m[dim - 1][dim - 1] >= 1, mats.values()))
    strict_set = frozenset(strict_indices)

    def _chk(ir: Tuple[int, SrsRule]) -> Tuple[int, int]:
        idx, r = ir
        ml = nat_word_mat(r.lhs, mats, dim)
        mr = nat_word_mat(r.rhs, mats, dim)
        weak_ok = all(map(lambda i: all(map(lambda j: ml[i][j] >= mr[i][j], range(dim))), range(dim)))
        if not weak_ok:
            return (1, 0)
        if idx in strict_set:
            return (0, 1) if _nat_strict_ok(ml, mr, dim, br_ok) else (1, 0)
        return (0, 0)

    res = tuple(map(_chk, enumerate(rules)))
    rv = sum(map(lambda p: p[0], res))
    so = sum(map(lambda p: p[1], res))
    tot = nn_v + tl_v + rv
    return {"valid": tot == 0 and so == len(strict_set), "dim": dim, "nonneg_viols": nn_v, "diag_viols": tl_v, "br_all_pos": br_ok, "rule_viols": rv, "strict_ok": so, "exact_viols": tot}


def verify_arctic_matrix_interpretation(rules: Sequence[SrsRule], mats: Dict[str, _IntMat], strict_indices: Sequence[int]) -> Dict[str, object]:
    """Exact integer verifier for an Arctic (max-plus) matrix interpretation (zero float trust)."""
    if not mats:
        return {"valid": False, "exact_viols": 1, "strict_ok": 0}
    dim = len(next(iter(mats.values())))
    strict_set = frozenset(strict_indices)

    def _chk(ir: Tuple[int, SrsRule]) -> Tuple[int, int]:
        idx, r = ir
        ml = arctic_word_mat(r.lhs, mats, dim)
        mr = arctic_word_mat(r.rhs, mats, dim)
        weak_ok = all(map(lambda i: all(map(lambda j: (mr[i][j] <= ARCTIC_NEG_INF) or (ml[i][j] >= mr[i][j]), range(dim))), range(dim)))
        if not weak_ok:
            return (1, 0)
        if idx in strict_set:
            ok = ml[0][0] > ARCTIC_NEG_INF and (mr[0][0] <= ARCTIC_NEG_INF or ml[0][0] > mr[0][0])
            return (0, 1) if ok else (1, 0)
        return (0, 0)

    res = tuple(map(_chk, enumerate(rules)))
    rv = sum(map(lambda p: p[0], res))
    so = sum(map(lambda p: p[1], res))
    return {"valid": rv == 0 and so == len(strict_set), "dim": dim, "rule_viols": rv, "strict_ok": so, "exact_viols": rv}


def _srs_alphabet(rules: Sequence[SrsRule]) -> Tuple[str, ...]:
    return tuple(sorted(set(chain.from_iterable(map(lambda r: r.lhs + r.rhs, rules)))))


def _exact_farkas_check(rules: Sequence[SrsRule], alphabet: Tuple[str, ...], dual_y: Sequence[Fraction], strict_indices: Sequence[int]) -> Dict[str, object]:
    nn_ok = all(map(lambda v: v >= 0, dual_y))
    s_sum = sum(map(lambda i: dual_y[i], strict_indices), Fraction(0))
    cols = tuple(map(lambda t: sum(map(lambda i: dual_y[i] * Fraction(rules[i].lhs.count(t) - rules[i].rhs.count(t)), range(len(rules))), Fraction(0)), alphabet))
    return {
        "certified": bool(nn_ok and all(map(lambda s: s <= 0, cols)) and s_sum > 0),
        "strict_sum": str(s_sum),
        "max_col_sum": str(max(cols)) if cols else "0",
        "positive_rules": tuple(map(lambda i: (rules[i].name, str(dual_y[i])), filter(lambda i: dual_y[i] > 0, range(len(rules))))),
    }


def solve_dim1_additive_lp_with_farkas(rules: Sequence[SrsRule], strict_indices: Optional[Sequence[int]] = None, nonneg_weights: bool = True) -> Dict[str, object]:
    """Exact `dim = 1` additive LP (`sum w(lhs) >= sum w(rhs)`) with exact `Fraction` Farkas dual."""
    alphabet = _srs_alphabet(rules)
    tok_idx = dict(map(lambda p: (p[1], p[0]), enumerate(alphabet)))
    n_tok, n_rules = len(alphabet), len(rules)
    s_idx = tuple(range(n_rules)) if strict_indices is None else tuple(strict_indices)
    if not HAS_SCIPY:
        return {"status": "SCIPY_MISSING", "n_rules": n_rules, "n_tok": n_tok}
    ns = len(s_idx)
    s_map = dict(map(lambda p: (p[1], p[0]), enumerate(s_idx)))
    c_obj = _np.concatenate([_np.zeros(n_tok), -_np.ones(ns)])

    def _row(ri: int) -> List[float]:
        r = rules[ri]
        def _put(d: Dict[int, int], p: Tuple[int, int]) -> Dict[int, int]:
            d[p[0]] = p[1]
            return d
        dmap = reduce(_put, map(lambda t: (tok_idx[t], r.lhs.count(t) - r.rhs.count(t)), alphabet), {})
        return list(map(lambda j: -float(dmap.get(j, 0)), range(n_tok))) + list(map(lambda j: 1.0 if (ri in s_map and j == s_map[ri]) else 0.0, range(ns)))

    a_ub = _np.array(list(map(_row, range(n_rules))), dtype=float)
    w_lo = 0.0 if nonneg_weights else -50.0
    res = _linprog(c_obj, A_ub=a_ub, b_ub=_np.zeros(n_rules), bounds=[(w_lo, 50.0)] * n_tok + [(0.0, 1.0)] * ns, method="highs")
    if not res.success:
        return {"status": "SOLVER_ERROR", "message": str(res.message)}
    max_strict = int(round(-float(res.fun)))
    if max_strict == ns and ns > 0:
        w_vals = tuple(map(lambda v: int(round(float(v) * 1000)), res.x[:n_tok]))
        mats = dict(map(lambda j: (alphabet[j], ((w_vals[j],),)), range(n_tok)))
        return {"status": "PROVED_SAT", "max_strict_removable": max_strict, "n_strict_target": ns, "weights": dict(zip(alphabet, w_vals)), "verifier": verify_arctic_matrix_interpretation(rules, mats, s_idx)}
    a_t = _np.array(list(map(lambda t: list(map(lambda r: float(r.lhs.count(t) - r.rhs.count(t)), rules)), alphabet)), dtype=float)
    a_eq_s = _np.array([[1.0 if i in s_map else 0.0 for i in range(n_rules)]], dtype=float)
    if nonneg_weights:
        fres = _linprog(_np.zeros(n_rules), A_ub=a_t, b_ub=_np.zeros(n_tok), A_eq=a_eq_s, b_eq=_np.array([1.0]), bounds=[(0.0, None)] * n_rules, method="highs")
    else:
        fres = _linprog(_np.zeros(n_rules), A_eq=_np.vstack([a_t, a_eq_s]), b_eq=_np.concatenate([_np.zeros(n_tok), _np.array([1.0])]), bounds=[(0.0, None)] * n_rules, method="highs")
    farkas: Dict[str, object] = {"certified": False}
    if fres.success:
        farkas = _exact_farkas_check(rules, alphabet, tuple(map(lambda v: Fraction(float(v)).limit_denominator(10 ** 6), fres.x)), s_idx)
    removable = tuple(map(lambda j: rules[s_idx[j]].name, filter(lambda j: res.x[n_tok + j] > 0.5, range(ns))))
    return {"status": "PROVED_UNSAT_FARKAS" if farkas.get("certified") else "PARTIAL_NO_FULL_CERT", "max_strict_removable": max_strict, "n_strict_target": ns, "removable_rule_names": removable, "residual_count": ns - max_strict, "farkas": farkas}


def _rand_mat(dim: int, semiring: str, rng: random.Random, bound: int) -> _IntMat:
    if semiring == "nat":
        return tuple(map(lambda i: tuple(map(lambda j: rng.randint(1 if (i == 0 and j == 0) or (i == dim - 1 and j == dim - 1) else 0, bound), range(dim))), range(dim)))
    ch = (ARCTIC_NEG_INF,) + tuple(range(-1, bound + 1))
    return tuple(map(lambda _i: tuple(map(lambda _j: rng.choice(ch), range(dim))), range(dim)))


def _score_mats(rules: Sequence[SrsRule], mats: Dict[str, _IntMat], dim: int, semiring: str, strict_set: frozenset) -> Tuple[int, int, Tuple[int, ...]]:
    mul_fn = nat_word_mat if semiring == "nat" else arctic_word_mat
    br_ok = all(map(lambda m: m[dim - 1][dim - 1] >= 1, mats.values())) if semiring == "nat" else False

    def _eval(ir: Tuple[int, SrsRule]) -> Tuple[int, int, int]:
        idx, r = ir
        ml, mr = mul_fn(r.lhs, mats, dim), mul_fn(r.rhs, mats, dim)
        if semiring == "nat":
            pen = sum(map(lambda i: sum(map(lambda j: max(0, mr[i][j] - ml[i][j]), range(dim))), range(dim)))
            ok = idx in strict_set and pen == 0 and _nat_strict_ok(ml, mr, dim, br_ok)
            return (pen, 1 if ok else 0, idx if ok else -1)
        pen = sum(map(lambda i: sum(map(lambda j: 0 if (mr[i][j] <= ARCTIC_NEG_INF or ml[i][j] >= mr[i][j]) else (50 if ml[i][j] <= ARCTIC_NEG_INF else (mr[i][j] - ml[i][j])), range(dim))), range(dim)))
        ok = idx in strict_set and pen == 0 and ml[0][0] > ARCTIC_NEG_INF and (mr[0][0] <= ARCTIC_NEG_INF or ml[0][0] > mr[0][0])
        return (pen, 1 if ok else 0, idx if ok else -1)

    vals = tuple(map(_eval, enumerate(rules)))
    return (sum(map(lambda p: p[0], vals)), sum(map(lambda p: p[1], vals)), tuple(filter(lambda i: i >= 0, map(lambda p: p[2], vals))))


def _mutate_mats(mats: Dict[str, _IntMat], alphabet: Tuple[str, ...], dim: int, semiring: str, rng: random.Random, bound: int) -> Dict[str, _IntMat]:
    tok, i, j = rng.choice(alphabet), rng.randrange(dim), rng.randrange(dim)
    old = mats[tok]
    nv = rng.randint(1 if (i == 0 and j == 0) or (i == dim - 1 and j == dim - 1) else 0, bound) if semiring == "nat" else rng.choice((ARCTIC_NEG_INF,) + tuple(range(-1, bound + 1)))
    out = dict(mats)
    out[tok] = old[:i] + (old[i][:j] + (nv,) + old[i][j + 1:],) + old[i + 1:]
    return out


def solve_nat_or_arctic_interpretation(
    rules: Sequence[SrsRule],
    dim: int = 2,
    semiring: str = "nat",
    strict_rule_names: Optional[Sequence[str]] = None,
    coeff_bound: int = 2,
    n_restarts: int = 6,
    steps_per_restart: int = 250,
    seed: int = 42,
) -> Dict[str, object]:
    """Search for verified natural/Arctic `dim`-D matrix interpretations (never claims heuristic failure is UNSAT)."""
    s_idx = tuple(range(len(rules))) if strict_rule_names is None else tuple(filter(lambda i: rules[i].name in frozenset(strict_rule_names), range(len(rules))))
    if dim == 1:
        return solve_dim1_additive_lp_with_farkas(rules, strict_indices=s_idx, nonneg_weights=(semiring == "nat"))
    alphabet, strict_set, rng = _srs_alphabet(rules), frozenset(s_idx), random.Random(seed)
    ver_fn = verify_nat_matrix_interpretation if semiring == "nat" else verify_arctic_matrix_interpretation

    def _run_restart(best_g: Tuple[int, int, Tuple[int, ...], Dict[str, _IntMat]], _ri: int) -> Tuple[int, int, Tuple[int, ...], Dict[str, _IntMat]]:
        m0 = dict(map(lambda t: (t, _rand_mat(dim, semiring, rng, coeff_bound)), alphabet))
        w0, s0, i0 = _score_mats(rules, m0, dim, semiring, strict_set)

        def _step(st: Tuple[int, int, Tuple[int, ...], Dict[str, _IntMat], int, int, Tuple[int, ...], Dict[str, _IntMat]], k: int) -> Tuple[int, int, Tuple[int, ...], Dict[str, _IntMat], int, int, Tuple[int, ...], Dict[str, _IntMat]]:
            cw, cs, ci, cm, bw, bs, bi, bm = st
            if bw == 0 and bs == len(strict_set):
                return st
            cand = _mutate_mats(cm, alphabet, dim, semiring, rng, coeff_bound)
            nw, ns, ni = _score_mats(rules, cand, dim, semiring, strict_set)
            ce, ne, be = 100 * cw - cs, 100 * nw - ns, 100 * bw - bs
            temp = max(0.2, 12.0 * (1.0 - k / float(max(1, steps_per_restart))))
            nc = (nw, ns, ni, cand) if (ne <= ce or rng.random() < math.exp((ce - ne) / temp)) else (cw, cs, ci, cm)
            nb = (nw, ns, ni, cand) if ne < be else (bw, bs, bi, bm)
            return nc + nb

        _cw, _cs, _ci, _cm, rw, rs, ri_idx, rm = reduce(_step, range(steps_per_restart), (w0, s0, i0, m0, w0, s0, i0, m0))
        return (rw, rs, ri_idx, rm) if (100 * rw - rs) < (100 * best_g[0] - best_g[1]) else best_g

    id_m = dict(map(lambda t: (t, nat_identity(dim) if semiring == "nat" else arctic_identity(dim)), alphabet))
    iw, is_, ii = _score_mats(rules, id_m, dim, semiring, strict_set)
    bw, bs, bi, bm = reduce(_run_restart, range(n_restarts), (iw, is_, ii, id_m))
    # Verify strictly over the exact claimed satisfied strict subset `bi` (and all weak rules).
    ver = ver_fn(rules, bm, bi) if (bw == 0 and bs > 0) else {"valid": False, "exact_viols": 0}
    full_ok = bool(ver.get("valid")) and bs == len(strict_set)
    return {"status": "PROVED_SAT" if full_ok else "NOT_FOUND_IN_BOUNDED_SEARCH", "semiring": semiring, "dim": dim, "n_rules": len(rules), "n_strict_target": len(strict_set), "best_weak_viols": bw, "best_strict_sat": bs, "coeff_bound": coeff_bound, "search_evals": n_restarts * steps_per_restart, "verifier": ver}


# ---------------------------------------------------------------------------
# 4. Exact Bottom-Up Myhill-Nerode Minimal DFA (Fixed-Length Languages)
# ---------------------------------------------------------------------------

def minimize_fixed_length_dfa(words: Sequence[Tuple[int, ...]], alphabet_size: int) -> Dict[str, object]:
    """Compute exact Myhill-Nerode minimal DFA for a fixed-length language via bottom-up signature hashing."""
    if not words:
        return {"length": 0, "alphabet_size": alphabet_size, "n_words": 0, "n_states_non_dead": 0, "n_states_total": 1, "states_per_level": (), "transitions": {}, "start_state": 0, "accept_state": -1, "zero_prefix_depth": 0, "transition_entropy": 0.0}
    word_len = len(words[0])
    wset = frozenset(words)
    if not all(map(lambda w: len(w) == word_len, wset)):
        raise ValueError("All words must share identical fixed length")
    init_acc = (dict(map(lambda w: (w, 1), wset)), (1,), 2, {})

    def _level_step(acc: Tuple[Dict[Tuple[int, ...], int], Tuple[int, ...], int, Dict[int, Tuple[int, ...]]], dj: int) -> Tuple[Dict[Tuple[int, ...], int], Tuple[int, ...], int, Dict[int, Tuple[int, ...]]]:
        nxt_map, counts, next_id, trans = acc
        parents = tuple(sorted(set(map(lambda p: p[:dj], nxt_map.keys()))))
        sig_pairs = sorted(map(lambda p: (tuple(map(lambda a: nxt_map.get(p + (a,), 0), range(alphabet_size))), p), parents), key=lambda pr: pr[0])
        groups = tuple(map(lambda kv: (kv[0], tuple(map(lambda item: item[1], kv[1]))), groupby(sig_pairs, key=lambda pr: pr[0])))
        sig_to_id = dict(map(lambda ig: (ig[1][0], next_id + ig[0]), enumerate(groups)))
        new_map = dict(chain.from_iterable(map(lambda g: map(lambda p: (p, sig_to_id[g[0]]), g[1]), groups)))
        new_trans = dict(trans)
        new_trans.update(map(lambda kv: (kv[1], kv[0]), sig_to_id.items()))
        return (new_map, (len(groups),) + counts, next_id + len(groups), new_trans)

    root_map, levels, next_id, trans = reduce(_level_step, range(word_len - 1, -1, -1), init_acc)
    start_state = root_map.get((), 0)
    zpath = tuple(takewhile(lambda k: reduce(lambda st, _s: trans.get(st, (0,) * alphabet_size)[0] if st != 0 else 0, range(k), start_state) != 0, range(1, word_len + 1)))
    internal = tuple(trans.values())
    ent = (sum(map(lambda row: math.log2(sum(map(lambda s: 1 if s != 0 else 0, row))) if sum(map(lambda s: 1 if s != 0 else 0, row)) >= 2 else 0.0, internal)) / float(len(internal))) if internal else 0.0
    return {"length": word_len, "alphabet_size": alphabet_size, "n_words": len(wset), "n_states_non_dead": next_id - 1, "n_states_total": next_id, "states_per_level": levels, "transitions": trans, "start_state": start_state, "accept_state": 1, "zero_prefix_depth": zpath[-1] if zpath else 0, "transition_entropy": round(ent, 6)}


def verify_dfa_accepts_exact(dfa: Dict[str, object], words: Sequence[Tuple[int, ...]], non_words: Sequence[Tuple[int, ...]]) -> int:
    """Return total acceptance/rejection mismatches against exact word sets."""
    trans: Dict[int, Tuple[int, ...]] = dfa["transitions"]  # type: ignore[assignment]
    start, acc = int(dfa["start_state"]), int(dfa["accept_state"])  # type: ignore[arg-type]
    def _ok(w: Sequence[int]) -> bool:
        return reduce(lambda st, sym: trans[st][sym] if st in trans else 0, w, start) == acc
    return sum(map(lambda w: 0 if _ok(w) else 1, words)) + sum(map(lambda w: 1 if _ok(w) else 0, non_words))


def verify_binary_msb_reflection_iso(pos_z_vals: Sequence[int], neg_z_vals: Sequence[int], bits: int) -> Dict[str, object]:
    """Verify binary MSB-first `bit_flip + [1]` reflection isomorphism between raw `Z_L^{(+1)}` and `Z_L^{(-1)}`."""
    def _to_bin(z: int) -> Tuple[int, ...]:
        return tuple(map(lambda k: (z >> k) & 1, range(bits - 1, -1, -1)))
    pos_w, neg_w = tuple(map(_to_bin, pos_z_vals)), tuple(map(_to_bin, neg_z_vals))
    set_mm = int(frozenset(map(lambda w: tuple(map(lambda b: 1 - b, w[:-1])) + (1,), pos_w)) != frozenset(neg_w))
    dp, dn = minimize_fixed_length_dfa(pos_w, 2), minimize_fixed_length_dfa(neg_w, 2)
    st_mm = int(dp["n_states_non_dead"] != dn["n_states_non_dead"])
    return {"bits": bits, "pos_states": dp["n_states_non_dead"], "neg_states": dn["n_states_non_dead"], "set_mismatch": set_mm, "state_mismatch": st_mm, "exact_viols": set_mm + st_mm}


# APAF Bioinformatics | base6_ca_srs_ops.py | Approved | 2026-12-22
