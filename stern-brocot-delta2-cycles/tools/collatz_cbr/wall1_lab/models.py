"""Layer 5 immutable domain hierarchy and Lean #580 arithmetic primitives for Wall 1 Lab."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from functools import cached_property, reduce
from itertools import accumulate, groupby, islice, repeat, takewhile
from typing import Dict, Sequence, Tuple

from ..core import carry_chain_length, exact_carry
from ..reciprocity import cycle_sum_C


class Verdict(str, Enum):
    """Tri-state falsification verdict used by FoilGate and all Layer 7 probes."""

    PASSED = "PASSED"
    KILLED = "KILLED"
    INCONCLUSIVE = "INCONCLUSIVE"


class AffineMap(ABC):
    """Abstract base class for generalised 2-adic shortcut maps y -> (a*y + c)/2 or y/2."""

    @property
    @abstractmethod
    def a(self) -> int:
        """Odd multiplicative slope on odd steps."""

    @property
    @abstractmethod
    def c(self) -> int:
        """Odd additive offset on odd steps."""

    @property
    def label(self) -> str:
        """Canonical human-readable label such as '3x+1' or '3x-5'."""
        sign = "+" if self.c >= 0 else "-"
        return f"{self.a}x{sign}{abs(self.c)}"

    @abstractmethod
    def step(self, x: int) -> int:
        """Evaluate one shortcut step."""

    @abstractmethod
    def parity(self, x: int) -> int:
        """Return 1 for odd states and 0 for even states."""

    @abstractmethod
    def is_odd_step(self, x: int) -> bool:
        """Return True iff x triggers the odd affine branch."""


@dataclass(frozen=True)
class ShortcutMap(AffineMap):
    """Immutable parametric shortcut map (a*x + c)/2 for odd x, x/2 for even x."""

    _a: int = 3
    _c: int = 1

    def __post_init__(self) -> None:
        if self._a <= 0 or self._a % 2 == 0:
            raise ValueError(f"Multiplier a must be a positive odd integer, got {self._a}")
        if self._c % 2 == 0:
            raise ValueError(f"Offset c must be an odd integer, got {self._c}")

    @property
    def a(self) -> int:
        return self._a

    @property
    def c(self) -> int:
        return self._c

    @cached_property
    def legacy_map_name(self) -> str | None:
        """Return the legacy collatz_cbr map key when applicable, else None."""
        if (self._a, self._c) == (3, 1):
            return "3x+1"
        if (self._a, self._c) == (3, -1):
            return "3x-1"
        if (self._a, self._c) == (5, 1):
            return "5x+1"
        return None

    def step(self, x: int) -> int:
        """Matches Lean 4 `offsetShortcutStep` identically across Z."""
        if x & 1:
            return (self._a * x + self._c) // 2
        return x // 2

    def parity(self, x: int) -> int:
        return x & 1

    def is_odd_step(self, x: int) -> bool:
        return (x & 1) == 1

    def iterate(self, x0: int, steps: int) -> Tuple[int, ...]:
        """Return the tuple (x_0, x_1, ..., x_steps) via loop-free accumulation."""
        if steps < 0:
            raise ValueError(f"steps must be non-negative, got {steps}")
        return tuple(accumulate(repeat(None, steps), lambda x, _: self.step(x), initial=x0))

    def parity_word(self, x0: int, length: int) -> "ParityWord":
        """Extract the LSB-first parity word matching Lean `#580` `offsetWord`."""
        return ParityWord.from_orbit(self, x0, length)

    def orbit(self, x0: int, horizon: int) -> "Orbit":
        """Construct an immutable Orbit handle for (self, x0, horizon)."""
        return Orbit(map=self, x0=x0, horizon=horizon)


def _group_run_entry(kv: Tuple[int, object]) -> Tuple[int, int]:
    bit_val, grp = kv
    return (bit_val, sum(1 for _ in grp))


@dataclass(frozen=True)
class ParityWord:
    """Immutable LSB-first binary parity word of fixed length `S`."""

    bits: int
    length: int

    def __post_init__(self) -> None:
        if self.length < 0:
            raise ValueError(f"length must be non-negative, got {self.length}")
        if self.bits < 0 or self.bits >= (1 << self.length):
            raise ValueError(f"bits {self.bits} out of range for length {self.length}")

    @classmethod
    def from_bits(cls, seq: Sequence[int | bool]) -> "ParityWord":
        """Construct a ParityWord from an explicit bit sequence [w_0, ..., w_{S-1}]."""
        bits_val = reduce(
            lambda acc, item: acc | ((1 if item[1] else 0) << item[0]),
            enumerate(seq),
            0,
        )
        return cls(bits=bits_val, length=len(seq))

    @classmethod
    def from_runs(cls, runs: Sequence[int], start_bit: int = 1) -> "ParityWord":
        """Construct an alternating-run word cleanly without expanding intermediate lists."""
        if start_bit not in (0, 1):
            raise ValueError(f"start_bit must be 0 or 1, got {start_bit}")

        def _append_run(acc: Tuple[int, int, int], run_len: int) -> Tuple[int, int, int]:
            bits_acc, offset, bit_val = acc
            if run_len < 0:
                raise ValueError(f"Run length must be non-negative, got {run_len}")
            added = (((1 << run_len) - 1) << offset) if (bit_val == 1 and run_len > 0) else 0
            return (bits_acc | added, offset + run_len, 1 - bit_val)

        bits_val, total_len, _ = reduce(_append_run, runs, (0, 0, start_bit))
        return cls(bits=bits_val, length=total_len)

    @classmethod
    def single_zero_run(cls, u: int, r: int, b: int) -> "ParityWord":
        """Construct Lean `#572`/`#580` word `1^u 0^r 1^b` of length u + r + b."""
        return cls.from_runs((u, r, b), start_bit=1)

    @classmethod
    def from_orbit(cls, shortcut_map: ShortcutMap, x0: int, length: int) -> "ParityWord":
        """Construct the parity word of `shortcut_map` starting at `x0` over `length` steps."""
        if length < 0:
            raise ValueError(f"length must be non-negative, got {length}")
        if length == 0:
            return cls(bits=0, length=0)
        states = shortcut_map.iterate(x0, length - 1)
        bits_val = reduce(
            lambda acc, item: acc | ((item[1] & 1) << item[0]),
            enumerate(states),
            0,
        )
        return cls(bits=bits_val, length=length)

    def bit(self, idx: int) -> int:
        """Return step bit w(idx) in {0, 1}."""
        if idx < 0 or idx >= self.length:
            raise IndexError(f"bit index {idx} out of range for length {self.length}")
        return (self.bits >> idx) & 1

    def prefix(self, sub_length: int) -> "ParityWord":
        """Return the prefix word on [0, sub_length)."""
        if sub_length < 0 or sub_length > self.length:
            raise ValueError(f"sub_length {sub_length} out of bounds [0, {self.length}]")
        mask = (1 << sub_length) - 1
        return ParityWord(bits=self.bits & mask, length=sub_length)

    @cached_property
    def as_tuple(self) -> Tuple[int, ...]:
        return tuple((self.bits >> t) & 1 for t in range(self.length))

    @cached_property
    def ones(self) -> int:
        return bin(self.bits).count("1")

    @cached_property
    def zeros(self) -> int:
        return self.length - self.ones

    @cached_property
    def run_lengths(self) -> Tuple[Tuple[int, int], ...]:
        """Tuple of (bit_value, run_length) pairs across the word."""
        return tuple(map(_group_run_entry, groupby(self.as_tuple)))

    @cached_property
    def zero_run_count(self) -> int:
        return sum(1 for bit_val, _ in self.run_lengths if bit_val == 0)

    @cached_property
    def trailing_ones(self) -> int:
        return sum(
            1
            for _ in takewhile(
                lambda t: ((self.bits >> t) & 1) == 1,
                range(self.length - 1, -1, -1),
            )
        )

    @cached_property
    def first_zero_idx(self) -> int:
        """Matches Lean `#574` `firstZeroIdx L w`: index of first 0 bit, or length if all 1s."""
        return sum(
            1
            for _ in takewhile(
                lambda t: ((self.bits >> t) & 1) == 1,
                range(self.length),
            )
        )

    @cached_property
    def word_c(self) -> int:
        """Exact Lean `wordC L w` numerator: 3*acc + 2^t on odd step, acc on even step."""
        return reduce(
            lambda acc, t: (3 * acc + (1 << t)) if ((self.bits >> t) & 1) else acc,
            range(self.length),
            0,
        )

    @cached_property
    def zero_word_c(self) -> int:
        """Exact Lean `#572`/`#580` `zeroWordC L w`: 3*acc on odd step, acc + 2^t on even step."""
        return reduce(
            lambda acc, t: (3 * acc) if ((self.bits >> t) & 1) else (acc + (1 << t)),
            range(self.length),
            0,
        )

    def _ballot_powers_stream(self, multiplier: int = 3) -> islice:
        states = accumulate(
            range(self.length),
            lambda st, t: (st[0] * 2, st[1] * (multiplier if ((self.bits >> t) & 1) else 1)),
            initial=(1, 1),
        )
        return islice(states, 1, None)

    def is_strict_ballot(self, multiplier: int = 3) -> bool:
        """Return True iff 2^t < multiplier^(onesTotal t w) for every 1 <= t <= length."""
        if self.length == 0:
            return True
        return all(st[0] < st[1] for st in self._ballot_powers_stream(multiplier))

    def ballot_prefix_depth(self, multiplier: int = 3) -> int:
        """Return the longest prefix L <= length satisfying 2^t < multiplier^(ones(t))."""
        return sum(
            1
            for _ in takewhile(
                lambda st: st[0] < st[1],
                self._ballot_powers_stream(multiplier),
            )
        )

    def legacy_cycle_sum(self) -> int:
        """Thin adapter to Layer 4 `reciprocity.cycle_sum_C`."""
        return cycle_sum_C(self.as_tuple)


@dataclass(frozen=True)
class Orbit:
    """Immutable orbit trajectory and `#564` checkpoint summary."""

    map: ShortcutMap
    x0: int
    horizon: int

    def __post_init__(self) -> None:
        if self.horizon < 0:
            raise ValueError(f"horizon must be non-negative, got {self.horizon}")

    @cached_property
    def states(self) -> Tuple[int, ...]:
        return self.map.iterate(self.x0, self.horizon)

    @cached_property
    def word(self) -> ParityWord:
        return ParityWord.from_bits(tuple(x & 1 for x in islice(self.states, self.horizon)))

    @cached_property
    def ballot_depth(self) -> int:
        return self.word.ballot_prefix_depth(multiplier=self.map.a)

    @cached_property
    def in_strict_ballot(self) -> bool:
        return self.ballot_depth >= self.horizon

    @cached_property
    def room0_depth(self) -> int:
        return sum(1 for _ in takewhile(lambda x: x >= self.x0, islice(self.states, 1, None)))

    @cached_property
    def is_periodic_cycle(self) -> bool:
        return self.horizon > 0 and self.states[self.horizon] == self.x0

    @cached_property
    def min_state(self) -> int:
        return min(self.states)

    @cached_property
    def is_forward_minimum(self) -> bool:
        return self.min_state == self.x0

    @cached_property
    def checkpoints(self) -> Dict[str, int]:
        """Extract exact `#564` midpoint and endpoint affine/multiplicative coordinates."""
        l1 = self.horizon // 2
        l2 = self.horizon
        w1 = self.word.prefix(l1)
        m1 = w1.ones
        m2 = self.word.ones
        return {
            "x0": self.x0,
            "y_L1": self.states[l1],
            "y_L2": self.states[l2],
            "L1": l1,
            "L2": l2,
            "m1": m1,
            "m2": m2,
            "pow3_m1": pow(self.map.a, m1),
            "pow3_m2": pow(self.map.a, m2),
            "word_c_L1": w1.word_c,
            "word_c_L2": self.word.word_c,
            "zero_c_L1": w1.zero_word_c,
            "zero_c_L2": self.word.zero_word_c,
        }

    @cached_property
    def carry_profile(self) -> Dict[str, object]:
        """Thin adapter to Layer 1 `exact_carry` and `carry_chain_length` for legacy maps."""
        legacy = self.map.legacy_map_name
        prefix_states = tuple(islice(self.states, self.horizon))
        if legacy is None or any(x < 0 for x in prefix_states):
            return {"supported": False, "legacy_map": legacy}
        chains = tuple(carry_chain_length(x, map_name=legacy) for x in prefix_states)
        carries = (
            tuple(exact_carry(x) for x in prefix_states)
            if legacy == "3x+1"
            else None
        )
        return {
            "supported": True,
            "legacy_map": legacy,
            "chain_lengths": chains,
            "max_chain_length": max(chains) if chains else 0,
            "total_carry": sum(carries) if carries is not None else None,
        }


@dataclass(frozen=True)
class Shell:
    """Dyadic target shell [2^B, 2^(B+1)) and translated subshells [k*2^B, (k+1)*2^B)."""

    B: int

    def __post_init__(self) -> None:
        if self.B < 1:
            raise ValueError(f"Shell bit width B must be >= 1, got {self.B}")

    @property
    def lo(self) -> int:
        return 1 << self.B

    @property
    def hi(self) -> int:
        return 1 << (self.B + 1)

    @property
    def horizon_21B(self) -> int:
        return 21 * self.B

    def odd_seeds(self) -> Tuple[int, ...]:
        return tuple(range(self.lo + 1, self.hi, 2))

    def live_core_seeds(self) -> Tuple[int, ...]:
        """Return seeds x0 = 2^B + 4*t + 3 in [2^B, 2^(B+1))."""
        if self.B < 2:
            return (self.lo + 1,) if (self.lo + 1) % 4 == 3 else ()
        return tuple(range(self.lo + 3, self.hi, 4))

    def translated_shell(self, k: int) -> Tuple[int, int]:
        """Return [k * 2^B, (k + 1) * 2^B)."""
        if k < 0:
            raise ValueError(f"Shell index k must be non-negative, got {k}")
        return (k * self.lo, (k + 1) * self.lo)

    def strict_ballot_survivors(
        self,
        shortcut_map: ShortcutMap | None = None,
        horizon: int | None = None,
        odd_only: bool = True,
        live_core_only: bool = False,
    ) -> Tuple[Orbit, ...]:
        """Return all strict-ballot surviving orbits inside [2^B, 2^(B+1)) at `horizon`."""
        sm = shortcut_map if shortcut_map is not None else ShortcutMap(3, 1)
        h = horizon if horizon is not None else 2 * self.B
        if live_core_only:
            seeds: Sequence[int] = self.live_core_seeds()
        elif odd_only:
            seeds = self.odd_seeds()
        else:
            seeds = tuple(range(self.lo, self.hi))
        orbits = map(lambda x0: sm.orbit(x0, h), seeds)
        return tuple(filter(lambda orb: orb.ballot_depth >= h, orbits))

    def translated_shell_survivors(
        self,
        k: int,
        shortcut_map: ShortcutMap | None = None,
        horizon: int | None = None,
    ) -> Tuple[Orbit, ...]:
        """Return strict-ballot surviving odd orbits inside translated shell k."""
        sm = shortcut_map if shortcut_map is not None else ShortcutMap(3, 1)
        h = horizon if horizon is not None else 2 * self.B
        lo_k, hi_k = self.translated_shell(k)
        first_odd = lo_k + 1 if (lo_k % 2 == 0) else lo_k
        orbits = map(lambda x0: sm.orbit(x0, h), range(first_odd, hi_k, 2))
        return tuple(filter(lambda orb: orb.ballot_depth >= h, orbits))


@dataclass(frozen=True)
class Ghost:
    """Rational and 2-adic ghost congruence witness for a ParityWord at shell scale B."""

    word: ParityWord
    B: int
    horizon_bits: int | None = None
    c: int = 1

    def __post_init__(self) -> None:
        if self.B < 1:
            raise ValueError(f"B must be >= 1, got {self.B}")
        if self.word.length < 1:
            raise ValueError("Ghost requires word length >= 1 so D = 3^m - 2^S is odd")
        if self.c % 2 == 0:
            raise ValueError(f"Offset c must be odd, got {self.c}")

    @property
    def S(self) -> int:
        return self.word.length

    @property
    def m(self) -> int:
        return self.word.ones

    @property
    def K(self) -> int:
        return self.horizon_bits if self.horizon_bits is not None else 21 * self.B

    @cached_property
    def D(self) -> int:
        """Supercritical denominator D = 3^m - 2^S (positive when 3^m > 2^S)."""
        return (3 ** self.m) - (1 << self.S)

    @property
    def is_supercritical(self) -> bool:
        return self.D > 0

    @property
    def word_c(self) -> int:
        return self.word.word_c

    @property
    def zero_word_c(self) -> int:
        return self.word.zero_word_c

    @cached_property
    def rational_value(self) -> Fraction | None:
        if self.D == 0:
            return None
        return Fraction(-self.c * self.word_c, self.D)

    @cached_property
    def z_mod_2K(self) -> int:
        """Unique residue z in [0, 2^K) solving D*z + c*wordC == 0 (mod 2^K)."""
        mod_2k = 1 << self.K
        return (-self.c * self.word_c * pow(self.D, -1, mod_2k)) % mod_2k

    @cached_property
    def in_target_box(self) -> bool:
        return self.z_mod_2K < (1 << (self.B + 1))

    @cached_property
    def in_shell(self) -> bool:
        return (1 << self.B) <= self.z_mod_2K < (1 << (self.B + 1))

    @cached_property
    def shell_index(self) -> int:
        return self.z_mod_2K >> self.B

    @cached_property
    def target_box_gap(self) -> int:
        """Distance above 2^(B+1) - 1 (0 when z_mod_2K lies inside [0, 2^(B+1)))."""
        cap = 1 << (self.B + 1)
        return 0 if self.z_mod_2K < cap else (self.z_mod_2K - cap + 1)


# APAF Bioinformatics | models.py | Approved | 2026-12-18
