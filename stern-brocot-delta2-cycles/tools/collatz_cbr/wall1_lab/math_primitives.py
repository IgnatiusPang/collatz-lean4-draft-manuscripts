"""Shared loop-free OOP mathematical primitives unifying reusable helpers across `wall1_lab/`."""

from __future__ import annotations

import cmath
from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, chain
import math
from typing import Dict, Sequence, Tuple

from ..core import binary_entropy, popcount
from ..walsh import fwht_radix2
from .domain_base import BaseDomainAnalyzer, mark_complex_slot as _mark_complex_slot
from .fourier_2adic import dlog_g5_shell, radix2_fft
from .grid2d import LOG2_DIV_LOG3, base3_digits, strict_ballot_words_exact


@dataclass(frozen=True)
class FoilSystemSpec:
    """Immutable specification of a target-shell map for 5-Foil comparative audits."""

    a_val: int
    c_val: int
    label: str
    lo_bound: int
    hi_bound: int
    floor_bound: int

    def as_tuple(self) -> Tuple[int, int, str, int, int, int]:
        """Return legacy 6-tuple `(a, c, label, lo, hi, floor)`."""
        return (self.a_val, self.c_val, self.label, self.lo_bound, self.hi_bound, self.floor_bound)


def default_foil_map_specs(
    b_len: int,
    foil3_floor: int,
) -> Tuple[Tuple[int, int, str, int, int, int], ...]:
    """Return standard 6-system target-shell comparison specifications."""
    lo_b = 1 << b_len
    hi_b = 1 << (b_len + 1)
    specs = (
        FoilSystemSpec(3, 1, "3x+1", lo_b, hi_b, lo_b),
        FoilSystemSpec(3, -1, "3x-1", lo_b, hi_b, lo_b),
        FoilSystemSpec(3, 5, "3x+5", lo_b, hi_b, lo_b),
        FoilSystemSpec(3, 13, "3x+13", lo_b, hi_b, lo_b),
        FoilSystemSpec(5, 1, "5x+1", lo_b, hi_b, lo_b),
        FoilSystemSpec(3, 1, "Foil3_k4", 4 << b_len, 5 << b_len, foil3_floor),
    )
    return tuple(map(lambda sp: sp.as_tuple(), specs))


DEFAULT_FIVE_FOIL_SPECS: Tuple[Tuple[int, int, str], ...] = (
    (3, 1, "3x+1"),
    (3, -1, "3x-1"),
    (3, 5, "3x+5"),
    (3, 13, "3x+13"),
    (5, 1, "5x+1"),
)


def _mark_ballot_ac_slot(
    buf: list,
    item: Tuple[int, ...],
    a_val: int,
    c_val: int,
    mask_b: int,
    mod_b: int,
    wt: float,
) -> list:
    m_cnt, c_word = item[0], item[1]
    x0 = (-c_val * pow(a_val, -m_cnt, mod_b) * c_word) & mask_b
    buf[x0] += wt
    return buf


@dataclass(frozen=True)
class TwoAdicSpectrumEngine(BaseDomainAnalyzer):
    """Immutable OOP engine for 2-adic Cramér/ballot spectra, top-conductors, DFT, and FWHT."""

    p_tilt: float = LOG2_DIV_LOG3
    a_val: int = 3
    c_val: int = 1

    @property
    def domain_name(self) -> str:
        return "two_adic_spectrum"

    def mu_step_ac(
        self,
        prev_mu: Tuple[complex, ...],
        p_val: float | None = None,
        a_val: int | None = None,
        c_val: int | None = None,
    ) -> Tuple[complex, ...]:
        """Advance Cramér-tilted spectrum `mu_{m-1}` to `mu_m` for arbitrary odd `(a, c)`."""
        p_use = self.p_tilt if p_val is None else p_val
        a_use = self.a_val if a_val is None else a_val
        c_use = self.c_val if c_val is None else c_val
        half = len(prev_mu)
        mod = 2 * half
        mask_half = half - 1
        mask_mod = mod - 1
        inv_a = pow(a_use, -1, mod)
        q0_val = 1.0 - p_use
        two_pi_over = -2j * math.pi / float(mod)

        def _eval_r(r_val: int) -> complex:
            r0 = r_val & mask_half
            ri = (r_val * inv_a) & mask_mod
            ang = (c_use * ri) & mask_mod
            return q0_val * prev_mu[r0] + p_use * cmath.exp(two_pi_over * float(ang)) * prev_mu[ri & mask_half]

        return tuple(map(_eval_r, range(mod)))

    def mu_tower_ac(
        self,
        max_b: int,
        p_val: float | None = None,
        a_val: int | None = None,
        c_val: int | None = None,
    ) -> Tuple[Tuple[complex, ...], ...]:
        """Build exact spectrum tower `(mu_0, ..., mu_{max_b})` in `O(2^{max_b})` loop-free."""
        init: Tuple[Tuple[complex, ...], ...] = ((1.0 + 0.0j,),)

        def _step(acc: Tuple[Tuple[complex, ...], ...], _b: int) -> Tuple[Tuple[complex, ...], ...]:
            return acc + (self.mu_step_ac(acc[-1], p_val=p_val, a_val=a_val, c_val=c_val),)

        return reduce(_step, range(max_b), init)

    @staticmethod
    def delta_from_mu(mu_m: Tuple[complex, ...]) -> Tuple[complex, ...]:
        """Return exact anti-periodic top-conductor projection `delta_m` across `Z/2^m Z`."""
        mod = len(mu_m)
        if mod < 2:
            return (0.0j,) * mod
        half = mod >> 1
        mask = mod - 1
        return tuple(map(lambda r: 0.5 * (mu_m[r] - mu_m[(r + half) & mask]), range(mod)))

    @staticmethod
    def strict_ballot_mu_table(b_len: int) -> Tuple[complex, ...]:
        """Build exact normalised DFT spectrum `mu_B^{bal}(r)` via `radix2_fft` (`e(+2 pi i)` sign)."""
        words = strict_ballot_words_exact(b_len)
        n_w = max(1, len(words))
        mod_b = 1 << b_len
        inv_n = 1.0 / float(n_w)

        def _accum(acc: list, item: Tuple[int, int, int]) -> list:
            acc[item[2]] += inv_n
            return acc

        dist = reduce(_accum, words, [0.0j] * mod_b)
        return radix2_fft(dist)

    @staticmethod
    def ballot_mu_and_weights(
        b_len: int,
        c_val: int = 1,
    ) -> Tuple[Tuple[complex, ...], Tuple[float, ...], int]:
        """Build exact strict-ballot spectrum `mu_B^{bal}` (`e(-2 pi i)` sign) and physical weights for `a = 3`."""
        mod_b = 1 << b_len
        mask_b = mod_b - 1
        words = strict_ballot_words_exact(b_len)
        n_bal = len(words)
        wt = 1.0 / float(n_bal) if n_bal > 0 else 0.0

        def _mark(buf: list, item: Tuple[int, int, int]) -> list:
            buf[(c_val * item[2]) & mask_b] += wt
            return buf

        prob_vec = reduce(_mark, words, [0.0] * mod_b)
        fft_bal = radix2_fft(tuple(map(lambda v: complex(v, 0.0), prob_vec)))
        mu_bal = tuple(map(lambda v: v.conjugate(), fft_bal))
        return mu_bal, tuple(prob_vec), n_bal

    @classmethod
    def ballot_delta_vec(
        cls,
        b_len: int,
        a_val: int = 3,
        c_val: int = 1,
    ) -> Tuple[Tuple[complex, ...], int]:
        """Build exact strict-ballot top-conductor `delta_B^{bal}` on `Z/2^B Z` loop-free."""
        mod_b = 1 << b_len
        mask_b = mod_b - 1
        if a_val == 3:
            words: Tuple[Tuple[int, ...], ...] = strict_ballot_words_exact(b_len)
        else:
            pow_a = tuple(map(lambda m: a_val ** m, range(b_len + 2)))

            def _step_w(cur: Tuple[Tuple[int, int], ...], t_idx: int) -> Tuple[Tuple[int, int], ...]:
                pow2_t = 1 << t_idx
                pow2_nxt = pow2_t << 1

                def _exp(st: Tuple[int, int]) -> Tuple[Tuple[int, int], ...]:
                    m_cnt, w_c = st
                    b0 = ((m_cnt, w_c),) if pow_a[m_cnt] > pow2_nxt else ()
                    b1 = ((m_cnt + 1, a_val * w_c + pow2_t),) if pow_a[m_cnt + 1] > pow2_nxt else ()
                    return b0 + b1

                return tuple(chain.from_iterable(map(_exp, cur)))

            words = reduce(_step_w, range(b_len), ((0, 0),))

        n_bal = len(words)
        wt = 1.0 / float(n_bal) if n_bal > 0 else 0.0
        prob_vec = reduce(
            lambda buf, it: _mark_ballot_ac_slot(buf, it, a_val, c_val, mask_b, mod_b, wt),
            words,
            [0.0] * mod_b,
        )
        fft_bal = radix2_fft(tuple(map(lambda v: complex(v, 0.0), prob_vec)))
        mu_bal = tuple(map(lambda v: v.conjugate(), fft_bal))
        return cls.delta_from_mu(mu_bal), n_bal

    @staticmethod
    def mellin_top_cs(
        mu_cur: Tuple[complex, ...],
        i_win: Tuple[int, ...],
        b_len: int,
    ) -> float:
        """Compute exact `#593` top-conductor (`cond = 2^B`) Cauchy-Schwarz bound."""
        n_ord = 1 << (b_len - 2)
        inv_n = 1.0 / float(n_ord)
        reps_5, dlog_pm = dlog_g5_shell(b_len)
        f_sq = tuple(map(lambda r: abs(mu_cur[r]) ** 2, reps_5))
        e_hat = radix2_fft(tuple(map(lambda v: complex(v, 0.0), f_sq)))
        c_buf = reduce(lambda buf, r: _mark_complex_slot(buf, dlog_pm[r]), i_win, [0.0j] * n_ord)
        c_hat = radix2_fft(c_buf)
        odd_us = tuple(range(1, n_ord, 2))
        e_top = sum(map(lambda u: abs(e_hat[u]) ** 2, odd_us))
        c_top = sum(map(lambda u: abs(c_hat[u]) ** 2, odd_us))
        return math.sqrt(e_top * c_top) * inv_n

    @staticmethod
    def radix2_forward_dft(vals: Sequence[complex]) -> Tuple[complex, ...]:
        """Return `sum_x vals[x] e(-2 pi i r x / N)` via `radix2_fft`."""
        n_mod = len(vals)
        mask = n_mod - 1
        fft_plus = radix2_fft(vals)
        return tuple(map(lambda r: fft_plus[(n_mod - r) & mask], range(n_mod)))

    @staticmethod
    def ifft_real_from_fft(fft_vec: Sequence[complex]) -> Tuple[float, ...]:
        """Compute exact real inverse DFT `(1/N) * sum_r fft_vec[r] e(-2 pi i r x / N)`."""
        inv_n = 1.0 / float(len(fft_vec))
        out_raw = radix2_fft(tuple(map(lambda z: z.conjugate(), fft_vec)))
        return tuple(map(lambda z: z.real * inv_n, out_raw))

    @classmethod
    def corr_fft(cls, a_vec: Sequence[float], b_fft_conj: Sequence[complex]) -> Tuple[float, ...]:
        """Compute circular cross-correlation `sum_x a[x+t] b[x]` from conjugated `DFT(b)`."""
        a_fft = radix2_fft(tuple(map(lambda v: complex(v, 0.0), a_vec)))
        prod = tuple(map(lambda pair: pair[0] * pair[1], zip(a_fft, b_fft_conj)))
        return cls.ifft_real_from_fft(prod)

    @staticmethod
    def fwht(vec: Sequence[float]) -> Tuple[float, ...]:
        """Return unnormalised radix-2 Fast Walsh-Hadamard Transform."""
        return fwht_radix2(vec)


@dataclass(frozen=True)
class Lattice2DReducer(BaseDomainAnalyzer):
    """Unified exact integer 2D Gauss-Lagrange lattice reducer for inner product `x1*x2 + W*c1*c2`."""

    weight_sq: int = 1

    @property
    def domain_name(self) -> str:
        return "lattice_2d_reducer"

    def reduce(
        self,
        v1: Tuple[int, int],
        v2: Tuple[int, int],
    ) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        """Return reduced shortest-first basis `(b1, b2)` under `<., .>_W`."""
        w_sq = max(1, int(self.weight_sq))
        u1_init = (int(v1[0]), int(v1[1]))
        u2_init = (int(v2[0]), int(v2[1]))

        def _nsq(vec: Tuple[int, int]) -> int:
            return vec[0] * vec[0] + w_sq * vec[1] * vec[1]

        if _nsq(u1_init) > _nsq(u2_init):
            u1_init, u2_init = u2_init, u1_init
        max_bits = max(
            1,
            abs(u1_init[0]).bit_length(),
            abs(u1_init[1]).bit_length(),
            abs(u2_init[0]).bit_length(),
            abs(u2_init[1]).bit_length(),
            w_sq.bit_length(),
        )
        max_steps = max(64, 4 * max_bits + 32)

        def _step(
            acc: Tuple[Tuple[int, int], Tuple[int, int], bool],
            _idx: int,
        ) -> Tuple[Tuple[int, int], Tuple[int, int], bool]:
            a_vec, b_vec, done = acc
            if done:
                return acc
            na = _nsq(a_vec)
            if na == 0:
                return (a_vec, b_vec, True)
            dot_ab = a_vec[0] * b_vec[0] + w_sq * a_vec[1] * b_vec[1]
            if 2 * abs(dot_ab) <= na:
                return (a_vec, b_vec, True)
            two_na = 2 * na
            q_val = ((2 * dot_ab + na) // two_na) if dot_ab >= 0 else (-((2 * (-dot_ab) + na) // two_na))
            if q_val == 0:
                return (a_vec, b_vec, True)
            b_new = (b_vec[0] - q_val * a_vec[0], b_vec[1] - q_val * a_vec[1])
            if _nsq(b_new) < na:
                return (b_new, a_vec, False)
            return (a_vec, b_new, True)

        out1, out2, _ = next(
            filter(lambda st: st[2], accumulate(range(max_steps), _step, initial=(u1_init, u2_init, False))),
            (u1_init, u2_init, True),
        )
        return (out2, out1) if _nsq(out2) < _nsq(out1) else (out1, out2)


@dataclass(frozen=True)
class InformationMetrics(BaseDomainAnalyzer):
    """Reusable torus distance, Shannon entropy, and KL divergence metrics."""

    @property
    def domain_name(self) -> str:
        return "information_metrics"

    @staticmethod
    def torus_dist(x_val: float, y_val: float) -> float:
        """Return circular distance `||x_val - y_val||_{R/Z}` on `[0, 1)`."""
        diff = abs((x_val - y_val) % 1.0)
        return min(diff, 1.0 - diff)

    @staticmethod
    def shannon_entropy_counts(counts: Counter) -> float:
        """Return Shannon entropy in bits for non-negative frequency dictionary `counts`."""
        tot = sum(counts.values())
        if tot <= 1:
            return 0.0
        f_tot = float(tot)
        pos = filter(lambda c: c > 0, counts.values())
        return -sum(map(lambda cnt: (float(cnt) / f_tot) * math.log2(float(cnt) / f_tot), pos))

    @staticmethod
    def kl_uniform(probs: Sequence[float]) -> float:
        """Return `D_KL(probs || Unif)` in bits."""
        n_len = len(probs)
        if n_len <= 1:
            return 0.0
        log_n = math.log2(float(n_len))
        return sum(map(lambda p: p * (math.log2(p) + log_n) if p > 0.0 else 0.0, probs))

    @staticmethod
    def kl_pair(p_vec: Sequence[float], q_vec: Sequence[float], eps: float = 1e-15) -> float:
        """Return `D_KL(p_vec || q_vec)` in bits with floor `eps`."""
        return sum(
            map(
                lambda pair: pair[0] * math.log2(pair[0] / max(eps, pair[1])) if pair[0] > 0.0 else 0.0,
                zip(p_vec, q_vec),
            )
        )

    @staticmethod
    def binary_entropy(p_val: float) -> float:
        """Return binary Shannon entropy `H_2(p)` in bits."""
        return binary_entropy(p_val)


@dataclass(frozen=True)
class Base3BitOps(BaseDomainAnalyzer):
    """Reusable base-2 popcount and base-3 digit-sum helpers safe on Python 3.9+."""

    @property
    def domain_name(self) -> str:
        return "base3_bit_ops"

    @staticmethod
    def pop2(val: int) -> int:
        """Return Hamming weight of non-negative integer `val`."""
        return popcount(val)

    @staticmethod
    def digits_base3(val: int, count: int | None = None) -> Tuple[int, ...]:
        """Return base-3 digits of non-negative `val` starting at least significant digit."""
        if val <= 0:
            return (0,) * (count if count is not None else 1)
        trit_len = count if count is not None else (max(1, int(math.ceil(val.bit_length() * 0.631)) + 2))
        return base3_digits(val, trit_len)

    @classmethod
    def sum_digits_base3(cls, val: int) -> int:
        """Return exact base-3 digit sum of non-negative integer `val`."""
        if val <= 0:
            return 0
        return sum(cls.digits_base3(val))


_DEFAULT_SPEC_ENGINE = TwoAdicSpectrumEngine()
mu_step_ac = _DEFAULT_SPEC_ENGINE.mu_step_ac
mu_tower_ac = _DEFAULT_SPEC_ENGINE.mu_tower_ac
delta_from_mu = TwoAdicSpectrumEngine.delta_from_mu
strict_ballot_mu_table = TwoAdicSpectrumEngine.strict_ballot_mu_table
ballot_mu_and_weights = TwoAdicSpectrumEngine.ballot_mu_and_weights
ballot_delta_vec = TwoAdicSpectrumEngine.ballot_delta_vec
mellin_top_cs = TwoAdicSpectrumEngine.mellin_top_cs
radix2_forward_dft = TwoAdicSpectrumEngine.radix2_forward_dft
ifft_real_from_fft = TwoAdicSpectrumEngine.ifft_real_from_fft
corr_fft = TwoAdicSpectrumEngine.corr_fft
torus_dist = InformationMetrics.torus_dist
shannon_entropy_counts = InformationMetrics.shannon_entropy_counts
kl_uniform = InformationMetrics.kl_uniform
kl_pair = InformationMetrics.kl_pair
pop2 = Base3BitOps.pop2
sum_digits_base3 = Base3BitOps.sum_digits_base3

__all__ = [
    "Base3BitOps",
    "DEFAULT_FIVE_FOIL_SPECS",
    "FoilSystemSpec",
    "InformationMetrics",
    "Lattice2DReducer",
    "TwoAdicSpectrumEngine",
    "ballot_delta_vec",
    "ballot_mu_and_weights",
    "corr_fft",
    "default_foil_map_specs",
    "delta_from_mu",
    "fwht_radix2",
    "ifft_real_from_fft",
    "kl_pair",
    "kl_uniform",
    "mellin_top_cs",
    "mu_step_ac",
    "mu_tower_ac",
    "pop2",
    "radix2_forward_dft",
    "shannon_entropy_counts",
    "strict_ballot_mu_table",
    "sum_digits_base3",
    "torus_dist",
]

# APAF Bioinformatics | math_primitives.py | Approved | 2026-12-19
