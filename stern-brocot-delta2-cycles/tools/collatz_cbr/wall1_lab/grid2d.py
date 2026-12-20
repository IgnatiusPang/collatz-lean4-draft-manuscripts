"""Shared foundational 2D-grid, Bohr slab, ballot-skeleton, frequency-regime, & carry transducer models."""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
import importlib
from itertools import accumulate, chain, combinations, takewhile
import math
from typing import Callable, Dict, Optional, Sequence, Tuple

from ..core import binary_entropy, signed_mod
from .domain_base import BaseDomainAnalyzer
from .models import ParityWord

LOG2_3 = math.log2(3.0)
LOG2_DIV_LOG3 = math.log(2.0) / math.log(3.0)
LOG2_DIV_LOG5 = math.log(2.0) / math.log(5.0)


@dataclass(frozen=True)
class CramerTilt:
    """Cramer-tilted binomial pair weights (q0, q1, q2) at p = log_3(2)."""

    p: float
    q0: float
    q1: float
    q2: float
    q_min: float

def _build_cramer_tilt(p_val: float = LOG2_DIV_LOG3) -> CramerTilt:
    q0 = (1.0 - p_val) ** 2
    q1 = 2.0 * p_val * (1.0 - p_val)
    q2 = p_val ** 2
    return CramerTilt(p=p_val, q0=q0, q1=q1, q2=q2, q_min=min(q0, q1, q2))

CRAMER_TILT = _build_cramer_tilt()

def v2(n: int) -> int:
    """Return exact 2-adic valuation of nonzero integer `n` (0 for `n == 0`)."""
    return (n & -n).bit_length() - 1 if n != 0 else 0

def v3(n_val: int, max_steps: Optional[int] = None) -> int:
    """Return loop-free 3-adic valuation `v_3(n_val)` for nonzero integers."""
    steps = max_steps if max_steps is not None else (abs(n_val).bit_length() + 1)
    if n_val == 0:
        return steps
    return sum(
        1
        for _ in takewhile(
            lambda v: v > 0 and (v % 3) == 0,
            accumulate(range(steps + 1), lambda acc, _: acc // 3, initial=abs(n_val)),
        )
    )

def is_odd_prime(n_val: int) -> bool:
    """Primality predicate on small odd integers loop-free via all()."""
    if n_val < 3 or (n_val & 1) == 0:
        return n_val == 2
    lim = int(math.isqrt(n_val))
    return all((n_val % d) != 0 for d in range(3, lim + 1, 2))

def base3_digits(val: int, count: int) -> Tuple[int, ...]:
    """Return `count` base-3 digits of `val` starting at the least significant digit."""
    def _step(acc: Tuple[int, list], _idx: int) -> Tuple[int, list]:
        cur, out = acc
        out.append(cur % 3)
        return (cur // 3, out)

    _, digits = reduce(_step, range(count), (val, []))
    return tuple(digits)

def word_c_from_mask(length: int, mask: int) -> Tuple[int, int]:
    """Return exact `(ones, wordC)` for length-`length` bitmask loop-free via reduce."""
    def _step(acc: Tuple[int, int], bit_idx: int) -> Tuple[int, int]:
        ones, wc = acc
        if (mask >> bit_idx) & 1:
            return (ones + 1, 3 * wc + (1 << bit_idx))
        return (ones, wc)

    return reduce(_step, range(length), (0, 0))

def slice_words(length: int, ones: int) -> Tuple[ParityWord, ...]:
    """Enumerate all words in W_{length, ones} loop-free via combinations."""
    if ones < 0 or ones > length:
        return ()

    def _bits_from_pos(pos_tuple: Tuple[int, ...]) -> ParityWord:
        bits_val = reduce(lambda acc, idx: acc | (1 << idx), pos_tuple, 0)
        return ParityWord(bits=bits_val, length=length)

    return tuple(map(_bits_from_pos, combinations(range(length), ones)))

def strict_continuation_density(k_ext: int, a_mult: int) -> float:
    """Exact fraction of 2^k words satisfying a_mult^(ones(t, w)) > 2^t for t = 1..k."""
    def _step(dp: Dict[int, int], t_step: int) -> Dict[int, int]:
        t_pow = 1 << t_step

        def _accum(acc: Dict[int, int], item: Tuple[int, int]) -> Dict[int, int]:
            m_val, cnt = item

            def _add(cur: Dict[int, int], dm: int) -> Dict[int, int]:
                nm = m_val + dm
                if (a_mult ** nm) > t_pow:
                    cur[nm] = cur.get(nm, 0) + cnt
                return cur

            return reduce(_add, (0, 1), acc)

        return reduce(_accum, dp.items(), {})

    final_dp = reduce(_step, range(1, k_ext + 1), {0: 1})
    return sum(final_dp.values()) / float(1 << k_ext)

def foil2_continuation_separation(
    k_sep: Sequence[int] = (6, 8, 10, 12),
    min_d5: float = 0.0,
) -> Tuple[Tuple[Dict[str, object], ...], bool]:
    """Evaluate strict-continuation density separation between 3x+1 and Foil 2 (5x+1)."""
    def _eval_sep(k_val: int) -> Dict[str, object]:
        d3 = strict_continuation_density(k_val, 3)
        d5 = strict_continuation_density(k_val, 5)
        return {
            "k": k_val,
            "dens_3x_plus_1": round(d3, 6),
            "dens_5x_plus_1": round(d5, 6),
            "foil2_separated": (d5 >= min_d5) and (d3 < d5),
        }

    sep_rows = tuple(map(_eval_sep, k_sep))
    return sep_rows, all(bool(row["foil2_separated"]) for row in sep_rows)

def strict_ballot_words_exact(b_len: int) -> Tuple[Tuple[int, int, int], ...]:
    """Enumerate all strict-ballot parity words of length `b_len` loop-free as `(ones, word_c, z_b)`."""
    if b_len <= 0:
        return ((0, 0, 0),)
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    pow3_tbl = tuple(pow(3, j) for j in range(b_len + 2))
    inv3_mod_tbl = tuple(pow(pow3_tbl[j] % mod_b, -1, mod_b) for j in range(b_len + 1))

    def _expand(state: Tuple[int, int], pow2_t: int, pow2_next: int) -> Tuple[Tuple[int, int], ...]:
        ones, c_val = state
        b0 = ((ones, c_val),) if pow3_tbl[ones] > pow2_next else ()
        b1 = ((ones + 1, 3 * c_val + pow2_t),) if pow3_tbl[ones + 1] > pow2_next else ()
        return b0 + b1

    def _step(cur: Tuple[Tuple[int, int], ...], t_idx: int) -> Tuple[Tuple[int, int], ...]:
        pow2_t = 1 << t_idx
        pow2_next = pow2_t << 1
        return tuple(chain.from_iterable(map(lambda st: _expand(st, pow2_t, pow2_next), cur)))

    end_states = reduce(_step, range(b_len), ((0, 0),))
    return tuple(
        map(
            lambda st: (st[0], st[1], (-inv3_mod_tbl[st[0]] * st[1]) & mask_b),
            end_states,
        )
    )

def strict_ballot_word_counts(max_t: int, a_val: int) -> Tuple[int, ...]:
    """Return exact strict-ballot parity-word counts `|C_t|` for `t = 0..max_t` loop-free."""
    pow_2 = tuple(1 << t for t in range(max_t + 1))
    pow_a = tuple(a_val ** m for m in range(max_t + 1))

    def _step(acc: Tuple[Dict[int, int], Tuple[int, ...]], t_next: int) -> Tuple[Dict[int, int], Tuple[int, ...]]:
        dp_cur, counts = acc
        p2 = pow_2[t_next]

        def _acc_m(nxt_dp: Dict[int, int], item: Tuple[int, int]) -> Dict[int, int]:
            m_val, cnt = item
            if pow_a[m_val] > p2:
                nxt_dp[m_val] = nxt_dp.get(m_val, 0) + cnt
            if m_val + 1 <= max_t and pow_a[m_val + 1] > p2:
                nxt_dp[m_val + 1] = nxt_dp.get(m_val + 1, 0) + cnt
            return nxt_dp

        dp_nxt = reduce(_acc_m, dp_cur.items(), {})
        return (dp_nxt, counts + (sum(dp_nxt.values()),))

    _, all_counts = reduce(_step, range(1, max_t + 1), ({0: 1}, (1,)))
    return all_counts

def shortcut_prefix_step(
    x0: int,
    steps: int,
    a_val: int,
    c_val: int,
) -> Tuple[int, int]:
    """Return `(ones_count, y_out)` after `steps` shortcut iterations of `a_val*x + c_val`."""
    def _step(acc: Tuple[int, int], _idx: int) -> Tuple[int, int]:
        ones_cnt, x_cur = acc
        if (x_cur & 1) == 0:
            return (ones_cnt, x_cur >> 1)
        return (ones_cnt + 1, (a_val * x_cur + c_val) >> 1)

    return reduce(_step, range(steps), (0, x0))

@dataclass(frozen=True)
class BallotSkeleton:
    """Weighted backward DP skeleton counts dp[s][j] (weight 2^{N1}) on pair steps."""

    p_pairs: int
    m_ones: int
    counts: Tuple[Dict[int, int], ...]
    ballot_constrained: bool = True

    @classmethod
    def build(
        cls,
        p_pairs: int,
        m_ones: int,
        *,
        ballot_constrained: bool = True,
    ) -> BallotSkeleton:
        """Build weighted backward DP count table with or without ballot truncation."""
        init = [dict() for _ in range(p_pairs + 1)]
        if (not ballot_constrained) or ((3 ** m_ones) > (4 ** p_pairs)):
            init[p_pairs][m_ones] = 1

        def _fill_step(dp_list: list, s_idx: int) -> list:
            nxt = dp_list[s_idx + 1]

            def _check_j(acc: Dict[int, int], j_val: int) -> Dict[int, int]:
                if ballot_constrained and s_idx > 0 and not ((3 ** j_val) > (4 ** s_idx)):
                    return acc
                tot = nxt.get(j_val, 0) + 2 * nxt.get(j_val + 1, 0) + nxt.get(j_val + 2, 0)
                if tot > 0:
                    acc[j_val] = tot
                return acc

            dp_list[s_idx] = reduce(_check_j, range(0, m_ones + 1), {})
            return dp_list

        filled = reduce(_fill_step, range(p_pairs - 1, -1, -1), init)
        return cls(
            p_pairs=p_pairs,
            m_ones=m_ones,
            counts=tuple(filled),
            ballot_constrained=ballot_constrained,
        )

    @property
    def total_weight(self) -> int:
        """Total weighted skeleton count starting from (s=0, j=0)."""
        return int(self.counts[0].get(0, 0))

    def has_state(self, s_idx: int, j_val: int) -> bool:
        """Return True iff `j_val` is active at step `s_idx`."""
        return j_val in self.counts[s_idx]

    def active_j(self, s_idx: int) -> Tuple[int, ...]:
        """Return sorted active `j` indices at step `s_idx`."""
        return tuple(sorted(self.counts[s_idx].keys()))

@dataclass(frozen=True)
class FrequencyRegime:
    """Three-regime 2D partition classification for a frequency r mod 2^k."""

    r: int
    regime: int
    xi: int
    tilde_xi: int
    mod_2k: int
    c_shell: int

    @classmethod
    def classify(
        cls,
        r_val: int,
        p3_m: int,
        mod_2k: int,
        c_shell: int,
    ) -> FrequencyRegime:
        """Partition nonzero r in [1, 2^k) exhaustively into Regime 1, 2, or 3."""
        xi_r = signed_mod(-r_val * p3_m, mod_2k)
        g2_r = signed_mod(2 * xi_r, mod_2k)
        if abs(xi_r) * c_shell < mod_2k:
            return cls(r=r_val, regime=3, xi=xi_r, tilde_xi=xi_r, mod_2k=mod_2k, c_shell=c_shell)
        if abs(g2_r) * c_shell < mod_2k:
            txi_r = signed_mod(xi_r - (mod_2k // 2), mod_2k)
            return cls(r=r_val, regime=2, xi=xi_r, tilde_xi=txi_r, mod_2k=mod_2k, c_shell=c_shell)
        return cls(r=r_val, regime=1, xi=xi_r, tilde_xi=xi_r, mod_2k=mod_2k, c_shell=c_shell)

    def as_tuple(self) -> Tuple[int, int, int]:
        """Return compact `(regime, xi, tilde_xi)` triple."""
        return (self.regime, self.xi, self.tilde_xi)

@dataclass(frozen=True)
class BohrSlabAnalyzer(BaseDomainAnalyzer):
    """Exact O(B * m1) Bohr DP and quiet-slab extractor for a 3-adic frequency."""

    bits: int
    m1: int
    k_ext: int
    thresh: float = 1.0 / 26.0

    @property
    def domain_name(self) -> str:
        return "bohr_slab"

    def dp_bohr_xi(self, xi: int) -> Dict[str, float]:
        """Evaluate swap-cosine UB, min sum(theta^2), and min loud steps for `xi`."""
        p_steps = self.bits // 2
        p3 = 3 ** self.m1
        eta = (xi * pow(1 << (self.bits + self.k_ext), -1, p3)) % p3
        inf_f = 1e18
        inf_i = 10 ** 9
        pow3_tbl = tuple(3 ** j for j in range(self.m1 + 1))

        def _step(
            state: Tuple[Tuple[float, ...], Tuple[float, ...], Tuple[int, ...], int],
            _s: int,
        ) -> Tuple[Tuple[float, ...], Tuple[float, ...], Tuple[int, ...], int]:
            dp_cos, dp_sq, dp_loud, p2 = state
            base = (eta * p2) % p3

            def _row_metrics(j_idx: int) -> Tuple[float, float, int]:
                p3_j = pow3_tbl[j_idx + 1] if j_idx < self.m1 else p3
                rem = abs(signed_mod(base, p3_j))
                th = rem / p3_j
                cos_v = abs(math.cos(math.pi * th))
                loud_v = 1 if (j_idx < self.m1 and th >= self.thresh) else 0
                return (cos_v, th * th, loud_v)

            step_info = tuple(map(_row_metrics, range(self.m1 + 1)))

            def _next_cos(j: int) -> float:
                v0 = dp_cos[j]
                v1 = (2.0 * step_info[j - 1][0] * dp_cos[j - 1]) if j >= 1 else 0.0
                v2 = dp_cos[j - 2] if j >= 2 else 0.0
                return v0 + v1 + v2

            def _next_sq(j: int) -> float:
                return min(
                    (
                        dp_sq[j - dj] + (step_info[j - dj][1] if j - dj < self.m1 else 0.0)
                        if j >= dj and dp_sq[j - dj] < inf_f
                        else inf_f
                    )
                    for dj in (0, 1, 2)
                )

            def _next_loud(j: int) -> int:
                return min(
                    (
                        dp_loud[j - dj] + (step_info[j - dj][2] if j - dj < self.m1 else 0)
                        if j >= dj and dp_loud[j - dj] < inf_i
                        else inf_i
                    )
                    for dj in (0, 1, 2)
                )

            nxt_cos = tuple(map(_next_cos, range(self.m1 + 1)))
            nxt_sq = tuple(map(_next_sq, range(self.m1 + 1)))
            nxt_loud = tuple(map(_next_loud, range(self.m1 + 1)))
            return (nxt_cos, nxt_sq, nxt_loud, (p2 * 4) % p3)

        init_cos = (1.0,) + (0.0,) * self.m1
        init_sq = (0.0,) + (inf_f,) * self.m1
        init_loud = (0,) + (inf_i,) * self.m1
        out_cos, out_sq, out_loud, _ = reduce(_step, range(p_steps), (init_cos, init_sq, init_loud, 1))
        if self.bits % 2 == 1:
            out_cos = tuple(
                out_cos[j] + (out_cos[j - 1] if j >= 1 else 0.0)
                for j in range(self.m1 + 1)
            )
        swap_ub = out_cos[self.m1] / math.comb(self.bits, self.m1)
        return {
            "xi": float(xi),
            "swap_ub": swap_ub,
            "swap_ub_sq": swap_ub * swap_ub,
            "min_sq_cost": out_sq[self.m1],
            "min_loud_steps": float(out_loud[self.m1]),
        }

    def largest_quiet_slab(self, xi_tilde: int) -> Tuple[int, int, int, int, int]:
        """Return max `(dj, a, b, j_a, u_a)` across all quiet transitions."""
        p_steps = self.bits // 2
        p3 = 3 ** self.m1
        eta = (xi_tilde * pow(1 << (self.bits + self.k_ext), -1, p3)) % p3
        pow3_tbl = tuple(3 ** j for j in range(self.m1 + 1))
        exact_26 = abs(self.thresh - (1.0 / 26.0)) < 1e-12

        def _step(
            state: Tuple[Tuple[Tuple[int, int, int], ...], int, Tuple[int, int, int, int, int]],
            s_idx: int,
        ) -> Tuple[Tuple[Tuple[int, int, int], ...], int, Tuple[int, int, int, int, int]]:
            cur_dp, p2, best = state
            base = (eta * p2) % p3

            def _row_meta(j_val: int) -> Tuple[bool, int]:
                p3j = pow3_tbl[j_val + 1]
                u_val = signed_mod(base, p3j)
                quiet = (26 * abs(u_val) < p3j) if exact_26 else (abs(u_val) < self.thresh * p3j)
                return (quiet, u_val)

            meta = tuple(map(_row_meta, range(self.m1)))

            def _next_cell(nj: int) -> Tuple[int, int, int]:
                def _pick(best_in: Tuple[int, int, int], dj: int) -> Tuple[int, int, int]:
                    oj = nj - dj
                    if oj < 0 or oj >= self.m1:
                        return best_in
                    run_j, a_s, u_a = cur_dp[oj]
                    if run_j < 0:
                        return best_in
                    is_q, cur_u = meta[oj]
                    if is_q:
                        cand = (run_j + dj, s_idx if run_j == 0 else a_s, cur_u if run_j == 0 else u_a)
                    else:
                        cand = (0, s_idx + 1, 0)
                    return cand if cand[0] >= best_in[0] else best_in

                return reduce(_pick, (0, 1, 2), (0, s_idx + 1, 0))

            nxt_dp = tuple(map(_next_cell, range(self.m1)))

            def _row_best(j_val: int) -> Tuple[int, int, int, int, int]:
                rj, a_s, u_a = nxt_dp[j_val]
                return (rj, a_s, s_idx + 1, max(0, j_val - rj), u_a)

            step_best = max(map(_row_best, range(self.m1)), key=lambda t: t[0])
            nxt_best = step_best if step_best[0] > best[0] else best
            return (nxt_dp, (p2 * 4) % p3, nxt_best)

        init_dp = tuple((0, 0, 0) if j == 0 else (-1, 0, 0) for j in range(self.m1))
        _, _, best_slab = reduce(_step, range(p_steps), (init_dp, 1, (0, 0, 0, 0, 0)))
        return best_slab

@dataclass(frozen=True)
class CarryDigitTransducer:
    """Exact 2D carry-digit transducer and Z_V / Z_half / Z_4 state classifier."""

    ALLOWED_ZHALF_TUPLES = ((0, 0, 0, 0), (2, 0, 2, 2), (0, 2, 2, 0), (1, 2, 0, 2))

    tv: Dict[Tuple[int, int], int]
    qh: Dict[Tuple[int, int], int]
    a_loc: Dict[Tuple[int, int], int]

    def step_holds(self, s_idx: int, j_val: int) -> bool:
        """Check 4*t_V(s, j) + q_H(s, j) == t_V(s+1, j) + 3*q_H(s, j+1)."""
        return (
            4 * self.tv[(s_idx, j_val)] + self.qh[(s_idx, j_val)]
            == self.tv[(s_idx + 1, j_val)] + 3 * self.qh[(s_idx, j_val + 1)]
        )

    def in_z_v(self, s_idx: int, j_val: int) -> bool:
        """Return True iff vertical double-zero Z_V holds at (s_idx + 1, j_val..j_val+1)."""
        return (self.tv[(s_idx + 1, j_val)] == 0) and (self.tv[(s_idx + 1, j_val + 1)] == 0)

    def in_z_half(self, s_idx: int, j_val: int) -> bool:
        """Return True iff near-1/2 state Z_half holds at (s_idx, j_val)."""
        return (
            (self.tv[(s_idx + 1, j_val)] in (0, 2))
            and (self.tv[(s_idx + 1, j_val + 1)] in (0, 2))
            and (self.qh[(s_idx, j_val)] in (0, 2))
        )

    def in_z_4(self, s_idx: int, j_val: int) -> bool:
        """Return True iff 4 | a_loc(s_idx, j_val + d) for d = 0, 1, 2."""
        return (
            (self.a_loc[(s_idx, j_val)] % 4 == 0)
            and (self.a_loc[(s_idx, j_val + 1)] % 4 == 0)
            and (self.a_loc[(s_idx, j_val + 2)] % 4 == 0)
        )

    def v2_trichotomy_holds(self, s_idx: int, j_val: int) -> bool:
        """Verify exact v_2(a_loc(s, j)) <-> q_H(s - 1, j) trichotomy for s >= 1."""
        if s_idx < 1:
            return True
        vv = v2(self.a_loc[(s_idx, j_val)])
        q_prev = self.qh[(s_idx - 1, j_val)]
        return (
            (vv == 0 and q_prev in (1, 3))
            or (vv == 1 and q_prev == 2)
            or (vv >= 2 and q_prev == 0)
        )

@dataclass(frozen=True)
class SwapGrid2D:
    """Exact 2D swap-generator grid with tilted DP & frequency classification."""

    b_len: int
    p_pairs: int
    m_ones: int
    k_win: int
    p3_m: int
    mod_2k: int
    alpha: Dict[Tuple[int, int], int]
    a_loc: Dict[Tuple[int, int], int]
    tv: Dict[Tuple[int, int], int]
    qh: Dict[Tuple[int, int], int]
    w_win: Dict[Tuple[int, int], int]

    @classmethod
    def build(
        cls,
        b_len: int,
        k_win: int,
        *,
        need_win: bool = False,
    ) -> SwapGrid2D:
        """Construct exact alpha, local inverse a, base-3 t_V, horizontal q_H, and 2-adic windows."""
        p_pairs = b_len // 2
        m_ones = int(b_len * LOG2_DIV_LOG3) + 1
        p3_m = 3 ** m_ones
        mod_2k = 1 << k_win

        def _build_s(
            acc: Tuple[
                Dict[Tuple[int, int], int],
                Dict[Tuple[int, int], int],
                Dict[Tuple[int, int], int],
                Dict[Tuple[int, int], int],
            ],
            s_idx: int,
        ) -> Tuple[
            Dict[Tuple[int, int], int],
            Dict[Tuple[int, int], int],
            Dict[Tuple[int, int], int],
            Dict[Tuple[int, int], int],
        ]:
            al_map, a_map, tv_map, w_map = acc
            u_exp = 2 * (p_pairs - s_idx)
            inv_u = pow(1 << u_exp, -1, p3_m)
            digs = base3_digits(inv_u, m_ones + 1)
            mod_uk = 1 << (u_exp + k_win)

            def _put_j(j_acc: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                cur_a, pow3 = j_acc
                cur_a = cur_a + digs[j_val] * pow3
                a_map[(s_idx, j_val)] = cur_a
                al_map[(s_idx, j_val)] = (3 ** (m_ones - 1 - j_val)) * cur_a
                tv_map[(s_idx, j_val)] = digs[j_val + 1] if (j_val + 1) < m_ones else 0
                if need_win:
                    neg_inv3 = (-pow(3 ** (j_val + 1), -1, mod_uk)) % mod_uk
                    w_map[(s_idx, j_val)] = neg_inv3 >> u_exp
                return (cur_a, pow3 * 3)

            reduce(_put_j, range(m_ones), (0, 1))
            return (al_map, a_map, tv_map, w_map)

        alpha, a_loc, tv_map, w_win = reduce(_build_s, range(p_pairs), ({}, {}, {}, {}))

        def _build_qh_s(qh_acc: Dict[Tuple[int, int], int], s_idx: int) -> Dict[Tuple[int, int], int]:
            def _put_qh(acc_row: Dict[Tuple[int, int], int], j_val: int) -> Dict[Tuple[int, int], int]:
                acc_row[(s_idx, j_val)] = (4 * alpha[(s_idx, j_val)] - alpha[(s_idx + 1, j_val)]) // p3_m
                return acc_row

            return reduce(_put_qh, range(m_ones), qh_acc)

        qh_map = reduce(_build_qh_s, range(max(0, p_pairs - 1)), {})
        return cls(
            b_len=b_len,
            p_pairs=p_pairs,
            m_ones=m_ones,
            k_win=k_win,
            p3_m=p3_m,
            mod_2k=mod_2k,
            alpha=alpha,
            a_loc=a_loc,
            tv=tv_map,
            qh=qh_map,
            w_win=w_win,
        )

    @property
    def transducer(self) -> CarryDigitTransducer:
        """Return CarryDigitTransducer view over `(tv, qh, a_loc)`."""
        return CarryDigitTransducer(tv=self.tv, qh=self.qh, a_loc=self.a_loc)

    def classify_frequency(self, r_val: int, c_shell: int) -> FrequencyRegime:
        """Classify nonzero frequency `r_val` modulo `2^k` into Regime 1, 2, or 3."""
        return FrequencyRegime.classify(r_val, self.p3_m, self.mod_2k, c_shell)

    def backward_tilted_dp(
        self,
        step_factor: Callable[[int, int], float],
        tilt: CramerTilt = CRAMER_TILT,
    ) -> float:
        """Run unified Cramer-tilted backward DP with caller-supplied `(s, j)` factor."""
        init_dp = [1.0] * (self.m_ones + 4)

        def _step_s(dp_cur: list, s_idx: int) -> list:
            j_hi = min(self.m_ones - 1, 2 * s_idx)

            def _step_j(ndp: list, j_val: int) -> list:
                fac = step_factor(s_idx, j_val)
                ndp[j_val] = (
                    tilt.q0 * dp_cur[j_val]
                    + tilt.q1 * fac * dp_cur[j_val + 1]
                    + tilt.q2 * dp_cur[j_val + 2]
                )
                return ndp

            return reduce(_step_j, range(j_hi + 1), [1.0] * (self.m_ones + 4))

        final_dp = reduce(_step_s, range(self.p_pairs - 1, -1, -1), init_dp)
        return float(final_dp[0])

    def tilted_g(self, r_val: int, tilt: CramerTilt = CRAMER_TILT) -> float:
        """Evaluate unsigned tilted `|cos|` supermartingale bound `g_r(0, 0)`."""
        def _fac(s_idx: int, j_val: int) -> float:
            th = float((r_val * self.alpha[(s_idx, j_val)]) % self.mod_2k) / float(self.mod_2k)
            return abs(math.cos(math.pi * th))

        return self.backward_tilted_dp(_fac, tilt=tilt)

    def tilted_h(self, r_val: int, tilt: CramerTilt = CRAMER_TILT) -> float:
        """Evaluate single-path Parseval `cos^2` supermartingale `h_r(0, 0)`."""
        def _fac(s_idx: int, j_val: int) -> float:
            th = float((r_val * self.alpha[(s_idx, j_val)]) % self.mod_2k) / float(self.mod_2k)
            return math.cos(math.pi * th) ** 2

        return self.backward_tilted_dp(_fac, tilt=tilt)

    def universal_odd_bound(self, odd_fac: float, tilt: CramerTilt = CRAMER_TILT) -> float:
        """Evaluate universal odd-step supermartingale with factor `odd_fac` at odd `a_loc`."""
        return self.backward_tilted_dp(
            lambda s_idx, j_val: odd_fac if (self.a_loc[(s_idx, j_val)] % 2 == 1) else 1.0,
            tilt=tilt,
        )

    def coset_geometric_bound(self, m_coset: int, tilt: CramerTilt = CRAMER_TILT) -> float:
        """Evaluate universal `2^m`-coset geometric-mean bound using `v_2(a_loc)`."""
        def _fac(s_idx: int, j_val: int) -> float:
            vv = min(v2(self.a_loc[(s_idx, j_val)]), m_coset)
            return 2.0 ** (-(1.0 - (2.0 ** (vv - m_coset))))

        return self.backward_tilted_dp(_fac, tilt=tilt)

    def coupled_twin_cross(
        self,
        r_val: int,
        tilt: CramerTilt = CRAMER_TILT,
    ) -> Tuple[float, float]:
        """Compute exact coupled `E[W_r * W_{r'}]` and `E[sqrt(W_r * W_{r'})]` for twin pair."""
        r_twin = r_val + (self.mod_2k // 2)

        def _c_prod(s_idx: int, j_val: int) -> float:
            al_v = self.alpha[(s_idx, j_val)]
            c1 = abs(math.cos(math.pi * ((r_val * al_v) % self.mod_2k) / float(self.mod_2k)))
            c2 = abs(math.cos(math.pi * ((r_twin * al_v) % self.mod_2k) / float(self.mod_2k)))
            return c1 * c2

        return (
            self.backward_tilted_dp(_c_prod, tilt=tilt),
            self.backward_tilted_dp(lambda s_idx, j_val: math.sqrt(_c_prod(s_idx, j_val)), tilt=tilt),
        )

    def exact_complex_fourier(self, r_val: int, tilt: CramerTilt = CRAMER_TILT) -> complex:
        """Compute exact complex Collatz Fourier amplitude mod `2^(2P)` at frequency `r_val`."""
        mod_2p = 1 << (2 * self.p_pairs)
        inv3_m = pow(self.p3_m, -1, mod_2p)
        two_pi_over = 2.0 * math.pi / float(mod_2p)
        init_dp = [1.0 + 0.0j] * (self.m_ones + 4)

        def _beta(s_idx: int, j_val: int) -> int:
            if j_val >= self.m_ones:
                return 0
            p3 = 3 ** (self.m_ones - 1 - j_val)
            return (-p3 * (1 << (2 * s_idx)) * inv3_m) % mod_2p

        def _step_s(dp_cur: list, s_idx: int) -> list:
            j_hi = min(self.m_ones - 1, 2 * s_idx)

            def _step_j(ndp: list, j_val: int) -> list:
                b10 = (r_val * _beta(s_idx, j_val)) % mod_2p
                b01 = (2 * b10) % mod_2p
                b11 = (b10 + 2 * ((r_val * _beta(s_idx, j_val + 1)) % mod_2p)) % mod_2p
                avg1 = 0.5 * (cmath.exp(1j * two_pi_over * b10) + cmath.exp(1j * two_pi_over * b01))
                e11 = cmath.exp(1j * two_pi_over * b11)
                ndp[j_val] = (
                    tilt.q0 * dp_cur[j_val]
                    + tilt.q1 * avg1 * dp_cur[j_val + 1]
                    + tilt.q2 * e11 * dp_cur[j_val + 2]
                )
                return ndp

            return reduce(_step_j, range(j_hi + 1), [1.0 + 0.0j] * (self.m_ones + 4))

        final_dp = reduce(_step_s, range(self.p_pairs - 1, -1, -1), init_dp)
        return complex(final_dp[0])

_COMPAT_REEXPORTS: Dict[str, str] = {
    "affine_block_operator_spectrum": "spectral_operators",
    "affine_mod_p_walk_and_divisor_profile": "spectral_operators",
    "bernstein_two_adic_conjugacy_orbit": "orbit_census",
    "best_2_3_convergent_chords": "orbit_census",
    "binomial_markov_conductor_shell_decomp": "fourier_2adic",
    "block_coset_collision_msq": "fourier_2adic",
    "branching_percolation_and_resultant_profile": "orbit_census",
    "build_rational_unwrapping_halo": "harmonic_barriers",
    "coset_energy_q_table": "fourier_2adic",
    "d_step_window_transfer_split": "fourier_2adic",
    "dlog_g5_shell": "fourier_2adic",
    "dlog_shell_reps": "fourier_2adic",
    "dual_compression_and_v3_shift_profile": "orbit_census",
    "dual_quotient_abc_champion_profile": "orbit_census",
    "dual_three_adic_carry_automaton_bits": "three_adic_ops",
    "exact_mu_single_r": "fourier_2adic",
    "exact_mu_table": "fourier_2adic",
    "exact_mu_table_ac": "fourier_2adic",
    "exact_mu_transfer_step": "fourier_2adic",
    "exact_three_adic_hamming_table": "three_adic_ops",
    "exact_three_adic_syracuse_table": "three_adic_ops",
    "hamming_slice_table": "fourier_2adic",
    "horizon_b_state_pair": "orbit_census",
    "hybrid_2adic_3adic_decomposition": "three_adic_ops",
    "inter_shell_signed_mellin_and_linear_arc": "harmonic_barriers",
    "interval_fourier_coeff": "fourier_2adic",
    "is_exact_cramer_hit": "harmonic_barriers",
    "krasikov_mod3_backward_and_return_profile": "three_adic_ops",
    "linear_mellin_even_odd": "fourier_2adic",
    "mat_mul_square": "spectral_operators",
    "match_odd_multiple_spike": "fourier_2adic",
    "mellin_alpha_crit": "fourier_2adic",
    "monotone_lyapunov_prefix_table": "orbit_census",
    "multiscale_lq_flattening_spectrum": "spectral_operators",
    "odd_shell_l2_closed_form": "fourier_2adic",
    "off_halo_moment_profile": "harmonic_barriers",
    "orbit_cycle_period_and_carry": "orbit_census",
    "postnikov_block_cancellation_ladder": "harmonic_barriers",
    "postnikov_two_adic_log_block": "harmonic_barriers",
    "power_iteration_sigma": "spectral_operators",
    "radix2_fft": "fourier_2adic",
    "radix3_fft": "three_adic_ops",
    "renyi_lq_entropies": "spectral_operators",
    "ruelle_sobolev_transfer_profile": "spectral_operators",
    "safe_radical_and_cofactor": "orbit_census",
    "shell_ballot_and_upward_exit_census": "orbit_census",
    "shifted_cross_spectrum_table": "fourier_2adic",
    "signed_mellin_halo_bulk_split": "harmonic_barriers",
    "strict_ballot_conductor_spectrum": "fourier_2adic",
    "strict_ballot_three_adic_spectrum": "three_adic_ops",
    "sum_product_energy_and_physical_lp_profile": "spectral_operators",
    "syracuse_ballot_three_adic_spectrum": "three_adic_ops",
    "three_adic_unit_dft": "three_adic_ops",
    "three_power_orbit_energy_step": "three_adic_ops",
    "two_adic_gauss_sum_table": "fourier_2adic",
    "two_block_yz_fourier_pair": "fourier_2adic",
    "two_checkpoint_chord_metrics": "orbit_census",
    "upward_exit_backward_preimage_profile": "orbit_census",
    "v3_weighted_lyapunov_step": "three_adic_ops",
    "vanderput_kl_transport_profile": "harmonic_barriers",
    "vdc_vaughan_top_shell_profile": "harmonic_barriers",
    "weighted_hamming_v_table": "fourier_2adic",
}

def __getattr__(name: str) -> object:
    """Lazy PEP 562 compatibility re-exports for split domain libraries (zero circular imports)."""
    mod_name = _COMPAT_REEXPORTS.get(name)
    if mod_name is not None:
        mod = importlib.import_module(f".{mod_name}", __package__)
        val = getattr(mod, name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = [
    "BallotSkeleton",
    "BohrSlabAnalyzer",
    "CRAMER_TILT",
    "CarryDigitTransducer",
    "CramerTilt",
    "FrequencyRegime",
    "LOG2_3",
    "LOG2_DIV_LOG3",
    "LOG2_DIV_LOG5",
    "SwapGrid2D",
    "affine_block_operator_spectrum",
    "affine_mod_p_walk_and_divisor_profile",
    "base3_digits",
    "bernstein_two_adic_conjugacy_orbit",
    "best_2_3_convergent_chords",
    "binary_entropy",
    "binomial_markov_conductor_shell_decomp",
    "block_coset_collision_msq",
    "branching_percolation_and_resultant_profile",
    "build_rational_unwrapping_halo",
    "coset_energy_q_table",
    "d_step_window_transfer_split",
    "dlog_g5_shell",
    "dlog_shell_reps",
    "dual_compression_and_v3_shift_profile",
    "dual_quotient_abc_champion_profile",
    "dual_three_adic_carry_automaton_bits",
    "exact_mu_single_r",
    "exact_mu_table",
    "exact_mu_table_ac",
    "exact_mu_transfer_step",
    "exact_three_adic_hamming_table",
    "exact_three_adic_syracuse_table",
    "foil2_continuation_separation",
    "hamming_slice_table",
    "horizon_b_state_pair",
    "hybrid_2adic_3adic_decomposition",
    "inter_shell_signed_mellin_and_linear_arc",
    "interval_fourier_coeff",
    "is_exact_cramer_hit",
    "is_odd_prime",
    "krasikov_mod3_backward_and_return_profile",
    "linear_mellin_even_odd",
    "mat_mul_square",
    "match_odd_multiple_spike",
    "mellin_alpha_crit",
    "monotone_lyapunov_prefix_table",
    "multiscale_lq_flattening_spectrum",
    "odd_shell_l2_closed_form",
    "off_halo_moment_profile",
    "orbit_cycle_period_and_carry",
    "postnikov_block_cancellation_ladder",
    "postnikov_two_adic_log_block",
    "power_iteration_sigma",
    "radix2_fft",
    "radix3_fft",
    "renyi_lq_entropies",
    "ruelle_sobolev_transfer_profile",
    "safe_radical_and_cofactor",
    "shell_ballot_and_upward_exit_census",
    "shifted_cross_spectrum_table",
    "shortcut_prefix_step",
    "signed_mellin_halo_bulk_split",
    "signed_mod",
    "slice_words",
    "strict_ballot_conductor_spectrum",
    "strict_ballot_three_adic_spectrum",
    "strict_ballot_word_counts",
    "strict_ballot_words_exact",
    "strict_continuation_density",
    "sum_product_energy_and_physical_lp_profile",
    "syracuse_ballot_three_adic_spectrum",
    "three_adic_unit_dft",
    "three_power_orbit_energy_step",
    "two_adic_gauss_sum_table",
    "two_block_yz_fourier_pair",
    "two_checkpoint_chord_metrics",
    "upward_exit_backward_preimage_profile",
    "v2",
    "v3",
    "v3_weighted_lyapunov_step",
    "vanderput_kl_transport_profile",
    "vdc_vaughan_top_shell_profile",
    "weighted_hamming_v_table",
    "word_c_from_mask",
]

# APAF Bioinformatics | grid2d.py | Approved | 2026-12-19
