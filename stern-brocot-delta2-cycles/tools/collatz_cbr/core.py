"""Core step operators, immutable OOP maps, and single-orbit diagnostics for CBR."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, islice, repeat, takewhile
import math
import random
from typing import Callable, Dict, List, Optional, Tuple

VALID_MAPS: Tuple[str, ...] = ("3x+1", "3x-1", "5x+1")
_MR_BASES: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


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
    a = x << 1
    b = x >> 1
    return a ^ b, ((a & b) << 1) | 1


def _ripple_once(state: Tuple[int, int], _idx: int) -> Tuple[int, int]:
    """Execute one binary carry-ripple half-adder round."""
    s_val, c_val = state
    if c_val == 0:
        return state
    return s_val ^ c_val, (s_val & c_val) << 1


def _first_match(iterable, default=None):
    """Return the first element from an iterator or `default` if empty."""
    return next(iter(iterable), default)


def popcount(n: int) -> int:
    """Return the Hamming weight (number of 1-bits) of a non-negative integer."""
    if n < 0:
        raise ValueError("popcount expects a non-negative integer")
    return bin(n).count("1")


def val2(n: int) -> int:
    """Return 2-adic valuation `v_2(n)` for positive `n` (or `0` for `n <= 0`)."""
    if n <= 0:
        return 0
    return (n & -n).bit_length() - 1


def trailing_ones_int(n: int) -> int:
    """Return `v_2(n + 1)`, the LSB trailing 1-bit run length of positive `n`."""
    if n <= 0:
        return 0
    m = n + 1
    return (m & -m).bit_length() - 1


def is_carry_active(n: int) -> bool:
    """Return True iff `n` is odd and contains at least one adjacent `11` pair."""
    return (n & 1) == 1 and (n & (n >> 1)) != 0


def signed_mod(val: int, mod: int) -> int:
    """Return balanced residue of `val` modulo `mod` in `(-mod/2, mod/2]`."""
    rem = val % mod
    return rem - mod if 2 * rem > mod else rem


def binary_entropy(p: float) -> float:
    """Return binary Shannon entropy `H_2(p)` in bits."""
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def fibonacci(n: int) -> int:
    """Return Fibonacci number `F_n` (`F_0 = 0, F_1 = 1`) via `functools.reduce`."""
    return reduce(lambda pair, _: (pair[1], pair[0] + pair[1]), range(n), (0, 1))[0]


def _is_probable_prime(n: int) -> bool:
    """Deterministic Miller-Rabin primality test for n < 3.317e24 (loop-free)."""
    if n < 2:
        return False
    if n in _MR_BASES:
        return True
    if any(map(lambda p: n % p == 0, _MR_BASES)):
        return False
    s_val = val2(n - 1)
    d_val = (n - 1) >> s_val

    def _passes_base(base: int) -> bool:
        if base >= n:
            return True
        x0 = pow(base, d_val, n)
        if x0 == 1 or x0 == n - 1:
            return True
        seq = accumulate(range(max(0, s_val - 1)), lambda x, _: (x * x) % n, initial=x0)
        return any(map(lambda val: val == n - 1, islice(seq, 1, None)))

    return all(map(_passes_base, _MR_BASES))


def _pollard_rho_split(n: int, seed: int = 1234567) -> int:
    """Find a non-trivial divisor of odd composite `n` using Brent/Floyd rho without loops."""
    if (n & 1) == 0:
        return 2
    rng = random.Random(seed)

    def _attempt(_attempt_idx: int) -> int:
        c_val = rng.randrange(1, n)
        y0 = rng.randrange(2, n)
        step_cap = max(128, int(8 * math.isqrt(n)) + 64)

        def _rho_step(state: Tuple[int, int, int], _i: int) -> Tuple[int, int, int]:
            x_cur, y_cur, d_cur = state
            if d_cur != 1:
                return state
            nx = (x_cur * x_cur + c_val) % n
            ny = (y_cur * y_cur + c_val) % n
            ny = (ny * ny + c_val) % n
            return nx, ny, math.gcd(abs(nx - ny), n)

        stream = accumulate(range(min(step_cap, 200000)), _rho_step, initial=(y0, y0, 1))
        found = _first_match(filter(lambda st: st[2] != 1, stream), (y0, y0, n))
        return found[2]

    cand = _first_match(filter(lambda d: 1 < d < n, map(_attempt, range(64))), 0)
    if cand > 0:
        return cand
    lim = math.isqrt(n)
    return _first_match(filter(lambda d: n % d == 0, range(3, lim + 1, 2)), n)


def _strip_prime_power(rem: int, divisor: int) -> Tuple[int, int]:
    """Divide `divisor` out of `rem` completely, returning `(new_rem, exponent)`."""
    if divisor <= 1 or rem % divisor != 0:
        return rem, 0
    max_exp = rem.bit_length() + 1
    stream = takewhile(
        lambda v: v % divisor == 0,
        accumulate(range(max_exp), lambda v, _: v // divisor, initial=rem),
    )
    steps = sum(map(lambda _: 1, stream))
    return rem // (divisor ** steps), steps


def _factor_small_prefix(n: int, limit: int = 1000) -> Tuple[Dict[int, int], int]:
    """Strip prime factors `<= limit` using `functools.reduce`."""
    candidates = (2,) + tuple(range(3, limit + 1, 2))

    def _step(acc: Tuple[Dict[int, int], int], d: int) -> Tuple[Dict[int, int], int]:
        counts, rem = acc
        if d * d > rem or rem % d != 0:
            return acc
        new_rem, exp = _strip_prime_power(rem, d)
        updated = dict(counts)
        updated[d] = updated.get(d, 0) + exp
        return updated, new_rem

    return reduce(_step, candidates, ({}, n))


def fast_prime_factors(n: int) -> List[Tuple[int, int]]:
    """Factor `n >= 1` in pure stdlib using trial division, Miller-Rabin, and Pollard rho."""
    if n < 1:
        raise ValueError("fast_prime_factors expects n >= 1")
    counts, rem = _factor_small_prefix(n, 1000)
    if rem <= 1:
        return sorted(counts.items())

    def _split_all(state: Tuple[Dict[int, int], Tuple[int, ...]], _step_idx: int) -> Tuple[Dict[int, int], Tuple[int, ...]]:
        cur_counts, pending = state
        if not pending:
            return state
        head, tail = pending[0], pending[1:]
        if head <= 1:
            return cur_counts, tail
        if _is_probable_prime(head):
            updated = dict(cur_counts)
            updated[head] = updated.get(head, 0) + 1
            return updated, tail
        div = _pollard_rho_split(head, seed=1234567 + _step_idx * 97 + head % 1009)
        if div <= 1 or div >= head:
            updated = dict(cur_counts)
            updated[head] = updated.get(head, 0) + 1
            return updated, tail
        return cur_counts, (div, head // div) + tail

    final_counts, _ = reduce(_split_all, range(max(8, 4 * rem.bit_length())), (counts, (rem,)))
    return sorted(final_counts.items())


@dataclass(frozen=True)
class OrbitTrace:
    """Immutable single-orbit trace produced by `CarryRippleMap.analyse_orbit`."""

    n: int
    max_steps: int
    steps_recorded: int
    stopping_time: Optional[int]
    steps_to_one: Optional[int]
    max_value: int
    ballot_cone_depth: int
    total_carry: int
    max_carry: int
    trace: Tuple[Dict[str, int | bool], ...]

    def to_dict(self) -> Dict[str, object]:
        """Convert to the canonical JSON-serialisable dictionary format."""
        return {
            "n": self.n,
            "max_steps": self.max_steps,
            "steps_recorded": self.steps_recorded,
            "stopping_time": self.stopping_time,
            "steps_to_one": self.steps_to_one,
            "max_value": self.max_value,
            "ballot_cone_depth": self.ballot_cone_depth,
            "total_carry": self.total_carry,
            "max_carry": self.max_carry,
            "trace": list(self.trace),
        }


@dataclass(frozen=True)
class CarryRippleMap:
    """Immutable OOP shortcut map supporting full (`r=None`) and `r`-bit carry-ripple dynamics."""

    map_name: str = "3x+1"
    max_ripples: Optional[int] = None

    def __post_init__(self) -> None:
        _validate_map_name(self.map_name)
        if self.max_ripples is not None and self.max_ripples < 0:
            raise ValueError("max_ripples must be non-negative or None")

    @property
    def multiplier(self) -> int:
        """Odd-step affine multiplier (`3` or `5`)."""
        return 5 if self.map_name == "5x+1" else 3

    def step(self, x: int) -> int:
        """Apply one shortcut step with full or truncated carry ripple."""
        if x < 0:
            raise ValueError("CarryRippleMap.step expects a non-negative integer")
        if (x & 1) == 0:
            return x >> 1
        if self.max_ripples is None:
            if self.map_name == "3x+1":
                return (3 * x + 1) // 2
            if self.map_name == "3x-1":
                return (3 * x - 1) // 2
            return (5 * x + 1) // 2
        s0, c0 = _initial_carry_state(x, self.map_name)
        return _ripple_exact(s0, c0, self.max_ripples)

    def carry_chain_length(self, x: int) -> int:
        """Return exact number of ripple-carry rounds until carry vanishes."""
        if x < 0:
            raise ValueError("carry_chain_length expects a non-negative integer")
        if (x & 1) == 0:
            return 0
        s0, c0 = _initial_carry_state(x, self.map_name)
        cap = x.bit_length() + 16
        stream = accumulate(range(cap), _ripple_once, initial=(s0, c0))
        return sum(map(lambda _: 1, takewhile(lambda st: st[1] != 0, stream)))

    def iterate(self, x: int, steps: int) -> int:
        """Iterate the map `steps` times from `x`."""
        return reduce(lambda cur, _: self.step(cur), range(steps), x)

    def room0_depth(self, x0: int, max_steps: int = 200) -> int:
        """Return longest prefix `L <= max_steps` staying at or above `x0`."""
        if x0 <= 0:
            raise ValueError("room0_depth expects a positive integer")
        stream = islice(accumulate(range(max_steps), lambda cur, _: self.step(cur), initial=x0), 1, None)
        return sum(map(lambda _: 1, takewhile(lambda val: val >= x0, stream)))

    def ballot_cone_depth(self, x0: int, max_steps: int = 200) -> int:
        """Return longest prefix `L <= max_steps` satisfying `2^t < mult^(ones(t))`."""
        if x0 <= 0:
            raise ValueError("ballot_cone_depth expects a positive integer")
        mult = self.multiplier

        def _adv(state: Tuple[int, int, int, bool], _t: int) -> Tuple[int, int, int, bool]:
            cur, p2, pm, _ok = state
            is_odd = (cur & 1) == 1
            np2 = p2 << 1
            npm = pm * mult if is_odd else pm
            ok = np2 < npm
            nxt = self.step(cur) if ok else cur
            return nxt, np2, npm, ok

        stream = islice(accumulate(range(max_steps), _adv, initial=(x0, 1, 1, True)), 1, None)
        return sum(map(lambda _: 1, takewhile(lambda st: st[3], stream)))

    def orbit_prefix_with_min(self, x0: int, L: int) -> Tuple[int, Tuple[int, ...], int]:
        """Return `(T^L(x0), parity_bits[0..L), min_{0 <= t < L} T^t(x0))`."""
        if L <= 0:
            return x0, (), x0
        states = tuple(accumulate(range(L), lambda cur, _: self.step(cur), initial=x0))
        prefix_states = states[:-1]
        bits = tuple(map(lambda v: v & 1, prefix_states))
        return states[-1], bits, min(prefix_states)

    def orbit_prefix(self, x0: int, L: int) -> Tuple[int, Tuple[int, ...]]:
        """Return `(T^L(x0), parity_bits[0..L))`."""
        end_x, bits, _ = self.orbit_prefix_with_min(x0, L)
        return end_x, bits

    def coeff_stopping_time(self, x0: int, max_L: int = 300) -> Optional[int]:
        """Return smallest `1 <= t <= max_L` with `3^(ones(t)) < 2^t`, or `None`."""
        mult = self.multiplier

        def _adv(state: Tuple[int, int, int, int], t_idx: int) -> Tuple[int, int, int, int]:
            cur, p2, pm, _t = state
            np2 = p2 << 1
            npm = pm * mult if (cur & 1) else pm
            nxt = cur if npm < np2 else self.step(cur)
            return nxt, np2, npm, t_idx

        stream = islice(
            accumulate(range(1, max_L + 1), _adv, initial=(x0, 1, 1, 0)),
            1,
            None,
        )
        hit = _first_match(filter(lambda st: st[2] < st[1], stream))
        return None if hit is None else hit[3]

    def trace_ballot_orbit(self, x0: int, L: int) -> Tuple[int, int, int, Tuple[int, ...], bool]:
        """Return `(final_y, ones_total, wordC, bits, is_strict_ballot)` loop-free."""
        mult = self.multiplier

        def _adv(
            state: Tuple[int, int, int, int, int, Tuple[int, ...], bool],
            t_idx: int,
        ) -> Tuple[int, int, int, int, int, Tuple[int, ...], bool]:
            cur, ones, wc, p2, pm, bits, ok = state
            bit = cur & 1
            n_ones = ones + bit
            n_wc = 3 * wc + (1 << t_idx) if bit else wc
            n_p2 = p2 << 1
            n_pm = pm * mult if bit else pm
            return self.step(cur), n_ones, n_wc, n_p2, n_pm, bits + (bit,), ok and (n_p2 < n_pm)

        final_y, ones_tot, wc_tot, _, _, bits_out, ok_out = reduce(
            _adv,
            range(L),
            (x0, 0, 0, 1, 1, (), True),
        )
        return final_y, ones_tot, wc_tot, bits_out, ok_out

    def analyse_orbit(self, n: int, max_steps: int = 200) -> OrbitTrace:
        """Analyse the Collatz shortcut orbit of `n`, recording carries and ballot-cone survival."""
        if n < 1:
            raise ValueError("analyse_orbit expects n >= 1")
        init_state = (n, 0, 1, 1, True, 0, None, 0 if n == 1 else None, n, 0, 0, None, False)

        def _adv(state, t_idx: int):
            cur, ones, pow2, pow3, in_cone, cone_d, stop_t, to_one, max_v, tot_c, max_c, _row, halted = state
            if halted:
                return state
            parity = cur & 1
            cf = carry_free_step(cur)
            carry = exact_carry(cur)
            nxt = cf + carry
            n_ones = ones + parity
            n_pow2 = pow2 << 1
            n_pow3 = pow3 * 3 if parity else pow3
            n_cone = in_cone and (n_pow2 < n_pow3)
            n_cone_d = (t_idx + 1) if n_cone else cone_d
            n_tot_c = tot_c + carry
            n_max_c = carry if carry > max_c else max_c
            n_max_v = nxt if nxt > max_v else max_v
            n_stop_t = (t_idx + 1) if (stop_t is None and nxt < n) else stop_t
            hit_one = nxt == 1
            n_to_one = (t_idx + 1) if (to_one is None and hit_one) else to_one
            row: Dict[str, int | bool] = {
                "step": t_idx,
                "x": cur,
                "parity": parity,
                "carry_free": cf,
                "exact_carry": carry,
                "next_x": nxt,
                "in_ballot_cone": n_cone,
            }
            return (nxt, n_ones, n_pow2, n_pow3, n_cone, n_cone_d, n_stop_t, n_to_one, n_max_v, n_tot_c, n_max_c, row, hit_one)

        stream = tuple(
            takewhile(
                lambda st: st[11] is not None,
                islice(accumulate(range(max_steps), _adv, initial=init_state), 1, None),
            )
        )
        # Keep rows strictly up to and including the first step reaching 1.
        def _trim(items: Tuple) -> Tuple:
            if not items:
                return ()
            before_done = tuple(takewhile(lambda st: not st[12], items))
            if len(before_done) < len(items):
                return before_done + (items[len(before_done)],)
            return before_done

        active = _trim(stream)
        rows = tuple(map(lambda st: st[11], active))
        last = active[-1] if active else init_state
        return OrbitTrace(
            n=n,
            max_steps=max_steps,
            steps_recorded=len(rows),
            stopping_time=last[6],
            steps_to_one=last[7],
            max_value=last[8],
            ballot_cone_depth=last[5],
            total_carry=last[9],
            max_carry=last[10],
            trace=rows,
        )


def _ripple_exact(s0: int, c0: int, max_ripples: int) -> int:
    """Propagate binary carry ripple for at most `max_ripples` rounds without loops."""
    if max_ripples == 0 or c0 == 0:
        return s0

    def _step(acc: Tuple[int, int], _idx: int) -> Tuple[int, int]:
        s_val, c_val = acc
        if c_val == 0:
            return acc
        return s_val ^ c_val, (s_val & c_val) << 1

    return reduce(_step, range(max_ripples), (s0, c0))[0]


def shortcut_step(x: int) -> int:
    """Compute one Collatz shortcut step: (3x + 1)/2 for odd x, x/2 for even x."""
    if x < 0:
        raise ValueError("shortcut_step expects a non-negative integer")
    return (3 * x + 1) // 2 if (x & 1) else (x >> 1)


def carry_free_step(x: int) -> int:
    """Compute the carry-free F_2[t] polynomial step: x XOR (x >> 1) if odd, else x >> 1."""
    if x < 0:
        raise ValueError("carry_free_step expects a non-negative integer")
    return (x ^ (x >> 1)) if (x & 1) else (x >> 1)


def exact_carry(x: int) -> int:
    """Compute exact non-negative carry term C_exact(x) = shortcut_step(x) - carry_free_step(x)."""
    if x < 0:
        raise ValueError("exact_carry expects a non-negative integer")
    return (2 * (x & (x >> 1)) + 1) if (x & 1) else 0


def truncated_carry_step(x: int, r: int) -> int:
    """Compute shortcut step with binary carries propagated for at most `r` ripple rounds."""
    if x < 0 or r < 0:
        raise ValueError("truncated_carry_step expects non-negative x and r")
    if (x & 1) == 0:
        return x >> 1
    s0 = x ^ (x >> 1)
    c0 = ((x & (x >> 1)) << 1) | 1
    return _ripple_exact(s0, c0, r)


def foil_shortcut_step(x: int, map_name: str = "3x+1") -> int:
    """Compute one shortcut step for 3x+1, 3x-1, or 5x+1."""
    return CarryRippleMap(map_name=map_name, max_ripples=None).step(x)


def foil_truncated_carry_step(x: int, r: int, map_name: str = "3x+1") -> int:
    """Compute shortcut step with `r` carry-ripple rounds for 3x+1, 3x-1, or 5x+1."""
    if x < 0 or r < 0:
        raise ValueError("foil_truncated_carry_step expects non-negative x and r")
    _validate_map_name(map_name)
    if (x & 1) == 0:
        return x >> 1
    s0, c0 = _initial_carry_state(x, map_name)
    return _ripple_exact(s0, c0, r)


def carry_chain_length(x: int, map_name: str = "3x+1") -> int:
    """Return the exact number of ripple-carry rounds until carry vanishes."""
    return CarryRippleMap(map_name=map_name).carry_chain_length(x)


def iter_step(x: int, steps: int, r: int | None = None, map_name: str = "3x+1") -> int:
    """Iterate either full shortcut step (`r is None`) or `r`-bit carry step."""
    return CarryRippleMap(map_name=map_name, max_ripples=r).iterate(x, steps)


def room0_depth(x0: int, max_steps: int = 200, r: int | None = None, map_name: str = "3x+1") -> int:
    """Return the longest prefix `L <= max_steps` staying at or above `x0`."""
    return CarryRippleMap(map_name=map_name, max_ripples=r).room0_depth(x0, max_steps=max_steps)


def ballot_cone_depth(x0: int, max_steps: int = 200, r: int | None = None, map_name: str = "3x+1") -> int:
    """Return the longest prefix `L <= max_steps` inside `2^t < mult^(ones(t))`."""
    return CarryRippleMap(map_name=map_name, max_ripples=r).ballot_cone_depth(x0, max_steps=max_steps)


def analyse_orbit(n: int, max_steps: int = 200) -> Dict[str, object]:
    """Analyse the Collatz shortcut orbit of `n`, recording carries and ballot-cone survival."""
    return CarryRippleMap("3x+1").analyse_orbit(n, max_steps=max_steps).to_dict()


def step_fn(map_name: str) -> Callable[[int], int]:
    """Return shortcut transition callable for `map_name` (`3x+1`, `3x-1`, or `5x+1`)."""
    cmap = CarryRippleMap(map_name=map_name)
    return shortcut_step if map_name == "3x+1" else cmap.step


def orbit_prefix_with_min(x0: int, L: int, map_name: str = "3x+1") -> Tuple[int, Tuple[int, ...], int]:
    """Return `(T^L(x0), parity_bits[0..L), min_{0 <= t < L} T^t(x0))`."""
    return CarryRippleMap(map_name=map_name).orbit_prefix_with_min(x0, L)


def orbit_prefix(x0: int, L: int, map_name: str = "3x+1") -> Tuple[int, Tuple[int, ...]]:
    """Return `(T^L(x0), parity_bits[0..L))`."""
    return CarryRippleMap(map_name=map_name).orbit_prefix(x0, L)


def trace_ballot_orbit(x0: int, L: int, map_name: str = "3x+1") -> Tuple[int, int, int, Tuple[int, ...], bool]:
    """Return `(final_y, ones_total, wordC, bits, is_strict_ballot)`."""
    return CarryRippleMap(map_name=map_name).trace_ballot_orbit(x0, L)


def word_stats(L: int, bits: Tuple[int, ...]) -> Tuple[int, int, int]:
    """Return `(onesTotal, wordC, zeroWordC)` for parity word `bits[0..L)`."""

    def _acc_step(acc: Tuple[int, int, int, int], item: Tuple[int, int]) -> Tuple[int, int, int, int]:
        k, b = item
        ones, wc, zc, rem = acc
        if b:
            return ones + 1, wc + (1 << k) * (3 ** (rem - 1)), zc, rem - 1
        return ones, wc, zc + (1 << k) * (3 ** rem), rem

    total_ones = sum(bits[:L])
    ones, wc, zc, _ = reduce(_acc_step, enumerate(bits[:L]), (0, 0, 0, total_ones))
    return ones, wc, zc


def is_strict_ballot(bits: Tuple[int, ...]) -> bool:
    """Return True iff `2^t < 3^(ones(t))` for every non-empty prefix `t >= 1`."""

    def _acc_step(acc: Tuple[bool, int, int], b: int) -> Tuple[bool, int, int]:
        ok, p2, p3 = acc
        np2 = p2 * 2
        np3 = p3 * 3 if b else p3
        return ok and (np2 < np3), np2, np3

    return reduce(_acc_step, bits, (True, 1, 1))[0]


def coeff_stopping_time(x0: int, max_L: int = 300, map_name: str = "3x+1") -> Optional[int]:
    """Return smallest `1 <= t <= max_L` with `3^(ones(t)) < 2^t`, or `None`."""
    return CarryRippleMap(map_name=map_name).coeff_stopping_time(x0, max_L=max_L)


def word_trailing_ones(L: int, bits: Tuple[int, ...]) -> int:
    """Return count of trailing `1`s at the end of `bits[:L]`."""
    return sum(map(lambda _: 1, takewhile(lambda b: b == 1, reversed(bits[:L]))))


def word_trailing_zeros(L: int, bits: Tuple[int, ...]) -> int:
    """Return count of trailing `0`s at the end of `bits[:L]`."""
    return sum(map(lambda _: 1, takewhile(lambda b: b == 0, reversed(bits[:L]))))


def forward_strict_ballot_words(L: int) -> List[Tuple[int, ...]]:
    """Enumerate all forward strict ballot words `w in {0, 1}^L` with `2^t < 3^(ones(t))` loop-free."""

    def _expand(cur: Tuple[Tuple[Tuple[int, ...], int, int], ...], _pos: int) -> Tuple[Tuple[Tuple[int, ...], int, int], ...]:
        def _children(item: Tuple[Tuple[int, ...], int, int]) -> Tuple[Tuple[Tuple[int, ...], int, int], ...]:
            pref, p2, p3 = item
            np2 = p2 << 1
            out1 = ((pref + (1,), np2, p3 * 3),) if np2 < p3 * 3 else ()
            out0 = ((pref + (0,), np2, p3),) if np2 < p3 else ()
            return out1 + out0

        return reduce(lambda a, b: a + b, map(_children, cur), ())

    return list(map(lambda item: item[0], reduce(_expand, range(L), (((), 1, 1),))))


# APAF Bioinformatics | core.py | Approved | 2026-12-19
