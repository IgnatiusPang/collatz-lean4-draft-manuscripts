"""Functional (loop-free) probes for 3-adic fiber collapse (#577) and half-Fibonacci basin (#578)."""

from __future__ import annotations

from functools import lru_cache, reduce
from typing import Dict, FrozenSet, Tuple

from .core import foil_shortcut_step, shortcut_step

COLLISION_X1: int = 7546248626171
COLLISION_X2: int = 7546248626175
COLLISION_L: int = 43
COLLISION_M: int = 28
COLLISION_Y: int = 19626209408962


def _fib(n: int) -> int:
    def rec(rem: int, a: int, b: int) -> int:
        return a if rem == 0 else rec(rem - 1, b, a + b)

    return rec(n, 0, 1)


def _trace_ballot_orbit(x0: int, L: int, map_name: str = "3x+1") -> Tuple[int, int, int, Tuple[int, ...], bool]:
    """Return (final_y, ones_total, wordC, bits, is_strict_ballot) recursively."""
    step = shortcut_step if map_name == "3x+1" else (lambda v: foil_shortcut_step(v, map_name))

    def rec(t: int, cur: int, ones: int, wc: int, p2: int, p3: int, bits: Tuple[int, ...], ok: bool):
        if t == L:
            return cur, ones, wc, bits, ok
        b = cur & 1
        n_ones = ones + b
        n_wc = 3 * wc + (1 << t) if b else wc
        n_p2 = p2 * 2
        n_p3 = p3 * 3 if b else p3
        n_ok = ok and (n_p2 < n_p3)
        return rec(t + 1, step(cur), n_ones, n_wc, n_p2, n_p3, bits + (b,), n_ok)

    return rec(0, x0, 0, 0, 1, 1, (), True)


def _strict_ballot_words_dp(L: int) -> Tuple[Tuple[int, int], ...]:
    """Generate (ones_total, wordC) across all strict ballot words of length L recursively."""

    def expand_step(cur: Tuple[Tuple[int, int], ...], t: int) -> Tuple[Tuple[int, int], ...]:
        two_t1 = 1 << (t + 1)
        pow2_t = 1 << t

        def step_item(item: Tuple[int, int]) -> Tuple[Tuple[int, int], ...]:
            m, c = item
            out0 = ((m, c),) if two_t1 < (3 ** m) else ()
            out1 = ((m + 1, 3 * c + pow2_t),) if two_t1 < (3 ** (m + 1)) else ()
            return out0 + out1

        return reduce(lambda a, b: a + b, map(step_item, cur), ())

    return reduce(expand_step, range(L), ((0, 0),))


def _check_mod4_and_injectivity(max_L_inj: int = 14) -> Tuple[int, int, int]:
    """Return (plus_mod4_viol, minus_mod4_viol, low_weight_mod3m_collisions)."""

    def check_L(L: int) -> Tuple[int, int]:
        def check_seed(x0: int) -> Tuple[int, int]:
            _, _, _, _, ok_p = _trace_ballot_orbit(x0, L, "3x+1")
            p_bad = int(ok_p and (x0 % 4 != 3))
            m_bad = 0
            if x0 >= 1:
                _, _, _, _, ok_m = _trace_ballot_orbit(x0, L, "3x-1")
                m_bad = int(ok_m and (x0 % 4 != 1))
            return p_bad, m_bad

        rows = tuple(map(check_seed, range(min(1 << L, 256))))
        return sum(map(lambda r: r[0], rows)), sum(map(lambda r: r[1], rows))

    mod4_rows = tuple(map(check_L, range(2, 9)))
    p_viol = sum(map(lambda r: r[0], mod4_rows))
    m_viol = sum(map(lambda r: r[1], mod4_rows))

    def coll_at_L(L: int) -> int:
        pairs = _strict_ballot_words_dp(L)
        keys = frozenset(map(lambda item: (item[0], item[1] % (3 ** item[0])), pairs))
        return len(pairs) - len(keys)

    inj_coll = sum(map(coll_at_L, range(1, max_L_inj + 1)))
    return p_viol, m_viol, inj_coll


def _check_wall1_shell_fibers(B_values: Tuple[int, ...] = (6, 7)) -> int:
    """Verify monochromatic weight lock and card <= 2 * B across Wall-1 shells."""

    def check_B(B: int) -> int:
        L = 21 * B
        lo, hi = 1 << B, 1 << (B + 1)

        def collect_seed(acc: Dict[int, list], x0: int) -> Dict[int, list]:
            y, m, _, _, ok = _trace_ballot_orbit(x0, L, "3x+1")
            if ok:
                acc.setdefault(y, []).append(m)
            return acc

        by_y = reduce(collect_seed, range(lo, hi), {})

        def fiber_bad(ms: list) -> int:
            return int(len(set(ms)) > 1 or len(ms) > 2 * B)

        return sum(map(fiber_bad, by_y.values()))

    return sum(map(check_B, B_values))


@lru_cache(None)
def _card_plus(L: int, y: int) -> int:
    if L == 0 or y % 3 == 0:
        return 1
    return _card_plus(L - 1, 2 * y) + (_card_plus(L - 1, (2 * y - 1) // 3) if y % 3 == 2 else 0)


@lru_cache(None)
def _card_minus(L: int, y: int) -> int:
    if L == 0 or y % 3 == 0:
        return 1
    return _card_minus(L - 1, 2 * y) + (_card_minus(L - 1, (2 * y + 1) // 3) if y % 3 == 1 else 0)


def _backward_set_plus(L: int, y: int) -> FrozenSet[int]:
    def step(s: FrozenSet[int]) -> FrozenSet[int]:
        def ex(z: int) -> FrozenSet[int]:
            return frozenset((2 * z, (2 * z - 1) // 3)) if z % 3 == 2 else frozenset((2 * z,))

        return reduce(lambda a, b: a | b, map(ex, s), frozenset())

    return reduce(lambda a, _i: step(a), range(L), frozenset((y,)))


def _backward_set_minus(L: int, y: int) -> FrozenSet[int]:
    def step(s: FrozenSet[int]) -> FrozenSet[int]:
        def ex(z: int) -> FrozenSet[int]:
            if z % 3 == 1 and (2 * z + 1) // 3 >= 1:
                return frozenset((2 * z, (2 * z + 1) // 3))
            return frozenset((2 * z,))

        return reduce(lambda a, b: a | b, map(ex, s), frozenset())

    return reduce(lambda a, _i: step(a), range(L), frozenset((y,)))


def _step_lo_mod27_zero(v: Tuple[int, ...]) -> Tuple[int, ...]:
    def entry(r: int) -> int:
        if r % 3 == 0:
            return 0
        if r % 3 == 1:
            return v[(2 * r) % 27]
        b = (2 * r - 1) // 3
        return v[(2 * r) % 27] + min(map(lambda k: v[(b + 9 * k) % 27], (0, 1, 2)))

    return tuple(map(entry, range(27)))


def _check_fin27_and_half_fib(max_L: int = 10, max_y: int = 150) -> Dict[str, object]:
    """Verify Fin 27 super-additivity and exact half-Fibonacci lower floor + saturation witnesses."""

    def hist_step(hist: Tuple[Tuple[int, ...], ...], _i: int) -> Tuple[Tuple[int, ...], ...]:
        return hist + (_step_lo_mod27_zero(hist[-1]),)

    init_zero = tuple(map(lambda r: 0 if r % 3 == 0 else 1, range(27)))
    hist0 = reduce(hist_step, range(31), (init_zero,))
    superadditive_ok = all(
        map(lambda r: hist0[26][r] + hist0[28][r] <= hist0[30][r] and hist0[27][r] + hist0[29][r] <= hist0[31][r], range(27))
    )

    def check_level(L: int) -> Tuple[int, int]:
        ys = tuple(filter(lambda y: y % 3 != 0, range(1, max_y + 1)))
        floor_target = _fib(L // 2 + 2)
        floor_viol = sum(map(lambda y: int(_card_plus(L, y) < floor_target), ys))
        jump_viol = sum(map(lambda y: int((L == 7 or L >= 9) and _card_plus(L, y) <= floor_target), ys))
        return floor_viol, jump_viol

    level_rows = tuple(map(check_level, range(max_L + 1)))
    sat_cases = ((0, 1), (1, 1), (2, 1), (3, 1), (4, 5), (5, 7), (6, 7), (8, 25))
    sat_ok = all(map(lambda pair: _card_plus(pair[0], pair[1]) == _fib(pair[0] // 2 + 2), sat_cases))
    jump_witness_ok = _card_plus(7, 7) == 6 and _card_plus(9, 25) == 10 and _card_plus(10, 34) == 14
    return {
        "fin27_superadditive_ok": superadditive_ok,
        "half_fib_floor_violations": sum(map(lambda r: r[0], level_rows)),
        "half_fib_jump_violations": sum(map(lambda r: r[1], level_rows)),
        "half_fib_saturation_ok": sat_ok,
        "half_fib_jump_witness_ok": jump_witness_ok,
    }


def _check_bipartite_ground_basin(max_L: int = 12, max_B: int = 9) -> Tuple[int, int]:
    """Verify disjoint 1<->2 cumulative basin vs 3x-1 monotone nesting and {5,17} permanent escapes."""

    def check_layer(L: int) -> int:
        sL = _backward_set_plus(L, 1)
        sL1 = _backward_set_plus(L + 1, 1)
        mL = _backward_set_minus(L, 1)
        mL1 = _backward_set_minus(L + 1, 1)
        cum_card = len(sL | sL1)
        return int(not sL.isdisjoint(sL1) or cum_card != len(sL) + len(sL1) or not mL.issubset(mL1) or len(mL1) <= len(mL))

    basin_viol = sum(map(check_layer, range(max_L)))

    def check_shell_escape(B: int) -> int:
        w5 = 5 << (B - 2)
        w17 = 17 << (B - 4)
        lo, hi = 1 << B, 1 << (B + 1)
        shell_bad = int(not (lo <= w5 < hi and lo <= w17 < hi and w5 != w17))

        def in_minus_basin(L: int) -> int:
            return int(w5 in _backward_set_minus(L, 1) or w17 in _backward_set_minus(L, 1))

        return shell_bad + sum(map(in_minus_basin, range(max_L + 1)))

    escape_viol = sum(map(check_shell_escape, range(5, max_B + 1)))
    return basin_viol, escape_viol


def probe_three_adic_fiber_collapse_and_half_fib_basin(
    max_L_inj: int = 14,
    max_L_fib: int = 10,
    max_y_fib: int = 150,
) -> Dict[str, object]:
    """Run Round 8 numerical verification probes for #577 and #578 without imperative loops."""
    plus_mod4_viol, minus_mod4_viol, low_weight_inj_coll = _check_mod4_and_injectivity(max_L_inj=max_L_inj)

    y1, m1, c1, w1, ok1 = _trace_ballot_orbit(COLLISION_X1, COLLISION_L, "3x+1")
    y2, m2, c2, w2, ok2 = _trace_ballot_orbit(COLLISION_X2, COLLISION_L, "3x+1")
    collision_witness_ok = (
        (1 << 42) <= COLLISION_X1 < COLLISION_X2 < (1 << 43)
        and COLLISION_X2 - COLLISION_X1 == 4
        and ok1
        and ok2
        and m1 == COLLISION_M
        and m2 == COLLISION_M
        and y1 == COLLISION_Y
        and y2 == COLLISION_Y
        and w1 != w2
        and (c1 - c2) == 4 * (3 ** COLLISION_M)
    )

    wall1_fiber_viol = _check_wall1_shell_fibers(B_values=(6, 7))
    fin27_info = _check_fin27_and_half_fib(max_L=max_L_fib, max_y=max_y_fib)
    bipartite_viol, minus_escape_viol = _check_bipartite_ground_basin(max_L=12, max_B=9)

    return {
        "plus_mod4_violations": plus_mod4_viol,
        "minus_mod4_violations": minus_mod4_viol,
        "max_L_inj_checked": max_L_inj,
        "low_weight_mod3m_collisions": low_weight_inj_coll,
        "collision_witness_pair": [COLLISION_X1, COLLISION_X2],
        "collision_witness_y": COLLISION_Y,
        "collision_witness_m": COLLISION_M,
        "collision_witness_ok": collision_witness_ok,
        "wall1_fiber_violations": wall1_fiber_viol,
        "fin27_superadditive_ok": fin27_info["fin27_superadditive_ok"],
        "half_fib_floor_violations": fin27_info["half_fib_floor_violations"],
        "half_fib_jump_violations": fin27_info["half_fib_jump_violations"],
        "half_fib_saturation_ok": fin27_info["half_fib_saturation_ok"],
        "half_fib_jump_witness_ok": fin27_info["half_fib_jump_witness_ok"],
        "bipartite_basin_violations": bipartite_viol,
        "minus_escape_violations": minus_escape_viol,
    }
