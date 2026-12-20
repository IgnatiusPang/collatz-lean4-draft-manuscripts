"""Shared post-#598/#599 pure-functional OOP algebraic primitives for Wall 1 Baby & Big-Picture engines.

Consolidates and generalises four core mathematical subsystems with zero imperative loops:
1. `AlignedRunPairChain` & `RunPairChainExtractor`: canonical run-pair extraction, `h_min`,
   `#598` `OrderedUnitTerm` builders, `#599` atomic `r_i in {1, 2}` unit compression, and
   `w`-window collective eliminants.
2. `RankPositionSliceDP`: exact `O(B * m)` popcount-independent rank-position single-slice
   Fourier evaluator (`z_B(w) == -sum_{j < m} 3^{-(j+1)} 2^{t_j} mod 2^B`) and physical
   twin-difference window profiler scaling past `B = 160` without `O(2^B)` FFTs.
3. `PolynomialJetEngine`: arbitrary-order (`s >= 0`) integer Hasse-Schmidt directional jet
   evaluator via truncated binomial polynomial convolution (valid in characteristic `0, 2, 3`)
   and dual SymPy `DomainMatrix` / stdlib `Fraction` rank-valuation profiler.
4. `SingleSliceMellinClearanceSolver`: unified `#593` / `#595` / `g_4 = 0` unsigned CS ceiling
   clearance calculator.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, groupby, product, starmap
import math
import operator
from typing import Dict, Optional, Sequence, Tuple

from .domain_base import (
    OrderedUnitTerm,
    eval_monomial,
    exact_det_int_fallback,
    monomial_exponents,
    rref_rank_mod_or_frac,
)
from .fourier_2adic import exact_mu_single_r, mellin_alpha_crit
from .grid2d import LOG2_DIV_LOG3, binary_entropy, v2, v3
from .models import Orbit
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    from sympy.polys.domains import GF, QQ
    from sympy.polys.matrices import DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    GF = QQ = DomainMatrix = None


def orbit_parity_bits(orbit: Orbit) -> Tuple[int, ...]:
    """Return exact LSB parity bits `(x_t & 1)` across `t = 0 .. L - 1`."""
    return tuple(map(lambda x_v: int(x_v) & 1, orbit.states[:-1]))


def default_champion_foil_specs(
    cap_270271_horizon: int = 163,
    foil_horizon: int = 120,
) -> Tuple[Tuple[str, int, int, int, int], ...]:
    """Return canonical benchmark specs for `3x+1` champions and `3x+c`/`5x+1` foils."""
    return (
        ("3x+1@27", 3, 1, 27, 58),
        ("3x+1@703", 3, 1, 703, 80),
        ("3x+1@10087", 3, 1, 10087, 104),
        ("3x+1@35655", 3, 1, 35655, 134),
        ("3x+1@270271", 3, 1, 270271, int(cap_270271_horizon)),
        ("3x+5@123", 3, 5, 123, 290),
        ("3x+13@19", 3, 13, 19, 235),
        ("3x-1@5", 3, -1, 5, int(foil_horizon)),
        ("5x+1@7", 5, 1, 7, int(foil_horizon)),
    )


def extract_general_run_pairs(
    orb: Orbit,
) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
    """Extract general `(states, times, u_vals, r_vals, q_vals)` from an odd-started `Orbit`."""
    states = orb.states
    bits = tuple(map(orb.word.bit, range(orb.word.length)))
    a_val, c_val, n_len = orb.map.a, orb.map.c, len(bits)
    if n_len < 2 or a_val != 3 or ((states[0] + c_val) & 1) != 0:
        return ((), (), (), (), ())
    init_u = next(filter(lambda off: off >= n_len or bits[off] != 1, range(n_len + 1)), 0)
    if init_u < 1 or init_u >= n_len:
        return ((), (), (), (), ())

    def _collect(
        acc: Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], int],
        _step: int,
    ) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], Tuple[int, ...], int]:
        st_t, tm_t, u_t, r_t, q_t, pos = acc
        if pos >= n_len or bits[pos] != 1:
            return (st_t, tm_t, u_t, r_t, q_t, n_len)
        u_len = next(filter(lambda off: pos + off >= n_len or bits[pos + off] != 1, range(n_len - pos + 1)), 0)
        r_start = pos + u_len
        if r_start >= n_len:
            return (st_t, tm_t, u_t, r_t, q_t, n_len)
        r_len = next(filter(lambda off: r_start + off >= n_len or bits[r_start + off] != 0, range(n_len - r_start + 1)), 0)
        nxt = r_start + r_len
        if nxt >= n_len:
            return (st_t, tm_t, u_t, r_t, q_t, n_len)
        cur_x, nxt_x = states[pos], states[nxt]
        if a_val == 3 and ((cur_x + c_val) % (1 << u_len) == 0):
            return (st_t + (nxt_x,), tm_t + (nxt,), u_t + (u_len,), r_t + (r_len,), q_t + ((cur_x + c_val) >> u_len,), nxt)
        return (st_t, tm_t, u_t, r_t, q_t, nxt)

    st_r, tm_r, u_r, r_r, q_r, _end = reduce(
        _collect,
        range(n_len // 2 + 1),
        ((states[0],), (0,), (), (), (), 0),
    )
    if not r_r:
        return ((), (), (), (), ())
    last_pos = tm_r[-1]
    last_u = next(filter(lambda off: last_pos + off >= n_len or bits[last_pos + off] != 1, range(n_len - last_pos + 1)), 0)
    if last_u < 1 or (states[last_pos] + c_val) % (1 << last_u) != 0:
        return ((), (), (), (), ())
    return (st_r, tm_r, u_r + (last_u,), r_r, q_r + (((states[last_pos] + c_val) >> last_u),))


def s_free_cofactor(n_val: int) -> int:
    """Return `|n| / (2^{v_2(n)} * 3^{v_3(n)})` for any integer `n` (`0` when `n == 0`)."""
    abs_n = abs(int(n_val))
    if abs_n == 0:
        return 0
    odd_part = abs_n >> v2(abs_n)
    return odd_part // (3 ** v3(odd_part))


@dataclass(frozen=True)
class AlignedRunPairChain:
    """Immutable run-pair chain `(u_0..u_d, r_0..r_{d-1}, q_0..q_d)` of an affine shortcut orbit."""

    a_val: int
    c_val: int
    x0: int
    horizon: int
    u_vals: Tuple[int, ...]
    r_vals: Tuple[int, ...]
    q_vals: Tuple[int, ...]
    odd_run_starts: Tuple[int, ...]

    @property
    def num_pairs(self) -> int:
        return len(self.r_vals)

    @property
    def h_min(self) -> int:
        """Minimal pairwise Case-2 adjacent height `min(min_j 2^{r_j}, min_{j>=1} 3^{u_j})`."""
        if not self.r_vals:
            return 0
        within_h = min(map(lambda r_v: 1 << r_v, self.r_vals))
        cross_h = min(map(lambda u_v: 3 ** u_v, self.u_vals[1:]))
        return min(within_h, cross_h)

    @property
    def atomic_r_le2_fraction(self) -> float:
        """Fraction of zero-runs satisfying `r_j in {1, 2}` (`#599` atomic compression share)."""
        if not self.r_vals:
            return 0.0
        cnt = len(tuple(filter(lambda r_v: r_v <= 2, self.r_vals)))
        return float(cnt) / float(len(self.r_vals))

    def build_ordered_unit_terms(
        self, max_pairs: Optional[int] = None
    ) -> Tuple[int, int, int, Tuple[OrderedUnitTerm, ...]]:
        """Build `(U_d, T_d, X_0_term, rhs_terms)` satisfying `2^{T_d} q_d - X_0 = sum(rhs_terms)`."""
        d_use = self.num_pairs if max_pairs is None else min(self.num_pairs, max(0, int(max_pairs)))
        if d_use == 0:
            return (0, 0, 0, ())
        u_d = sum(self.u_vals[:d_use])
        step_shifts = tuple(
            map(lambda j: self.r_vals[j] + self.u_vals[j + 1], range(d_use))
        )
        t_pref = tuple(accumulate(step_shifts, initial=0))
        u_pref = tuple(accumulate(self.u_vals[:d_use], initial=0))
        t_d = t_pref[d_use]
        x0_term = (3 ** u_d) * self.q_vals[0]

        def _pair_terms(j_idx: int) -> Tuple[OrderedUnitTerm, OrderedUnitTerm]:
            e_exp = u_d - u_pref[j_idx + 1]
            t_j = t_pref[j_idx]
            r_j = self.r_vals[j_idx]
            return (
                OrderedUnitTerm(coeff=-self.c_val, e=e_exp, E=t_j),
                OrderedUnitTerm(coeff=self.c_val, e=e_exp, E=t_j + r_j),
            )

        terms = tuple(chain.from_iterable(map(_pair_terms, range(d_use))))
        return (u_d, t_d, x0_term, terms)

    def build_atomic_compressed_terms(
        self, max_pairs: Optional[int] = None
    ) -> Tuple[int, int, Tuple[OrderedUnitTerm, ...]]:
        """Collapse `r_j in {1, 2}` pairs (`2^1 - 1 = 1`, `2^2 - 1 = 3`) into single `{2, 3}`-unit terms."""
        d_use = self.num_pairs if max_pairs is None else min(self.num_pairs, max(0, int(max_pairs)))
        if d_use == 0:
            return (0, 0, ())
        u_d = sum(self.u_vals[:d_use])
        step_shifts = tuple(map(lambda j: self.r_vals[j] + self.u_vals[j + 1], range(d_use)))
        t_pref = tuple(accumulate(step_shifts, initial=0))
        u_pref = tuple(accumulate(self.u_vals[:d_use], initial=0))
        t_d = t_pref[d_use]

        def _compressed(j_idx: int) -> Tuple[OrderedUnitTerm, ...]:
            e_exp = u_d - u_pref[j_idx + 1]
            t_j = t_pref[j_idx]
            r_j = self.r_vals[j_idx]
            if r_j == 1:
                return (OrderedUnitTerm(coeff=self.c_val, e=e_exp, E=t_j),)
            if r_j == 2:
                return (OrderedUnitTerm(coeff=self.c_val, e=e_exp + 1, E=t_j),)
            return (
                OrderedUnitTerm(coeff=-self.c_val, e=e_exp, E=t_j),
                OrderedUnitTerm(coeff=self.c_val, e=e_exp, E=t_j + r_j),
            )

        terms = tuple(chain.from_iterable(map(_compressed, range(d_use))))
        return (u_d, t_d, terms)

    def window_eliminants(self, window_size: int = 4) -> Tuple[Dict[str, object], ...]:
        """Compute exact `w`-step collective eliminants `2^{T_w} q_{i+w} - a^{U_w} q_i = c * D_w`."""
        w_sz = max(1, int(window_size))
        if self.num_pairs < w_sz:
            return ()

        def _eval_win(i0: int) -> Dict[str, object]:
            t_w = sum(self.r_vals[i0 : i0 + w_sz]) + sum(self.u_vals[i0 + 1 : i0 + w_sz + 1])
            u_w = sum(self.u_vals[i0 : i0 + w_sz])
            lhs = (1 << t_w) * self.q_vals[i0 + w_sz] - (self.a_val ** u_w) * self.q_vals[i0]
            exact_div = (lhs % self.c_val) == 0 if self.c_val != 0 else False
            d_w = (lhs // self.c_val) if self.c_val != 0 else 0
            u_end = self.u_vals[i0 + w_sz]
            abs_dw = abs(d_w)
            return {
                "start_pair": i0,
                "T_w": t_w,
                "U_w": u_w,
                "D_w": d_w,
                "exact_divisible": exact_div,
                "v2_D_w": v2(abs_dw) if abs_dw > 0 else 0,
                "v3_D_w": v3(abs_dw) if abs_dw > 0 else 0,
                "excess_bits_over_T_sub_u": (
                    math.log2(float(max(1, abs_dw))) - float(t_w - u_end)
                ),
            }

        return tuple(map(_eval_win, range(self.num_pairs - w_sz + 1)))


class RunPairChainExtractor:
    """Stateless pure-functional extractor turning any `Orbit` into an `AlignedRunPairChain`."""

    @staticmethod
    def orbit_parity_bits(orbit: Orbit) -> Tuple[int, ...]:
        """Return exact LSB parity bits `(x_t & 1)` across `t = 0 .. L - 1`."""
        return tuple(map(lambda x_v: int(x_v) & 1, orbit.states[:-1]))

    @classmethod
    def extract(cls, orbit: Orbit) -> AlignedRunPairChain:
        """Extract aligned odd/even run pairs starting at the first odd step."""
        bits = cls.orbit_parity_bits(orbit)
        states = tuple(orbit.states)
        a_val, c_val = int(orbit.map.a), int(orbit.map.c)
        groups = tuple(map(lambda kg: (kg[0], len(tuple(kg[1]))), groupby(bits)))
        starts = tuple(accumulate(map(lambda g: g[1], groups), initial=0))[:-1]
        runs = tuple(map(lambda pair: (pair[1][0], pair[0], pair[1][1]), zip(starts, groups)))
        odd_indices = tuple(map(lambda ir: ir[0], filter(lambda ir: ir[1][0] == 1, enumerate(runs))))
        if not odd_indices:
            return AlignedRunPairChain(a_val, c_val, orbit.x0, orbit.horizon, (), (), (), ())
        tail = runs[odd_indices[0] :]
        if len(tail) < 3:
            return AlignedRunPairChain(a_val, c_val, orbit.x0, orbit.horizon, (), (), (), ())
        trimmed = tail if tail[-1][0] == 1 else tail[:-1]
        if len(trimmed) < 3:
            return AlignedRunPairChain(a_val, c_val, orbit.x0, orbit.horizon, (), (), (), ())
        odd_runs = trimmed[0::2]
        zero_runs = trimmed[1::2]
        u_vals = tuple(map(lambda r: int(r[2]), odd_runs))
        r_vals = tuple(map(lambda r: int(r[2]), zero_runs))
        h_starts = tuple(map(lambda r: int(r[1]), odd_runs))
        q_vals = tuple(map(lambda r: (int(states[r[1]]) + c_val) >> int(r[2]), odd_runs))
        return AlignedRunPairChain(
            a_val=a_val,
            c_val=c_val,
            x0=int(orbit.x0),
            horizon=int(orbit.horizon),
            u_vals=u_vals,
            r_vals=r_vals,
            q_vals=q_vals,
            odd_run_starts=h_starts,
        )


@dataclass(frozen=True)
class RankPositionSliceDP:
    """Exact `O(B * m)` popcount-independent rank-position DP for `H_{B, m}(r)` & twin windows.

    Uses the exact identity for `w` with ones at `0 <= t_0 < t_1 < ... < t_{m-1} < B`:
        `(-a^{-m} * c * wordC_B(w)) == sum_{j=0}^{m-1} (-c * a^{-(j+1)} * 2^{t_j}) (mod 2^B)`.
    """

    a_val: int = 3
    c_val: int = 1

    def eval_slice_at_r(self, b_len: int, m_ones: int, r_val: int) -> complex:
        """Evaluate `H_{B, m}(r)` in `O(B * m)` operations without `O(2^B)` FFTs."""
        if m_ones < 0 or m_ones > b_len:
            return 0.0j
        if m_ones == 0:
            return 1.0 + 0.0j
        mod = 1 << b_len
        two_pi_over = 2j * math.pi / float(mod)
        inv_a_pows = tuple(
            map(
                lambda j_idx: (-int(r_val) * self.c_val * pow(self.a_val, -(j_idx + 1), mod)) % mod,
                range(m_ones),
            )
        )
        init_dp: Tuple[complex, ...] = (1.0 + 0.0j,) + (0.0j,) * m_ones

        def _step_t(dp: Tuple[complex, ...], t_idx: int) -> Tuple[complex, ...]:
            pow2_t = 1 << t_idx
            j_hi = min(m_ones, t_idx + 1)

            def _next_j(j_val: int) -> complex:
                if j_val > j_hi:
                    return 0.0j
                ang = (inv_a_pows[j_val - 1] * pow2_t) % mod
                return dp[j_val] + cmath.exp(two_pi_over * float(ang)) * dp[j_val - 1]

            return (1.0 + 0.0j,) + tuple(map(_next_j, range(1, m_ones + 1)))

        return reduce(_step_t, range(b_len), init_dp)[m_ones]

    def reconstruct_mu_at_r(
        self,
        b_len: int,
        r_val: int,
        p_val: float = LOG2_DIV_LOG3,
    ) -> Tuple[complex, float]:
        """Reconstruct `mu_B(r)` from `H_{B, 0..B}(r)` and return `(recon_val, abs_err_vs_mu)`."""
        q_val = 1.0 - p_val
        recon = sum(
            map(
                lambda m_v: (p_val ** m_v)
                * (q_val ** (b_len - m_v))
                * self.eval_slice_at_r(b_len, m_v, r_val),
                range(b_len + 1),
            )
        )
        if self.a_val == 3 and self.c_val == 1:
            ref = exact_mu_single_r(b_len, r_val, p_val=p_val)
            return (recon, abs(recon - ref))
        return (recon, 0.0)

    @staticmethod
    def physical_twin_diff_window(
        b_len: int,
        k_win: int,
        p_val: float = LOG2_DIV_LOG3,
    ) -> Dict[str, object]:
        """Evaluate `100%`-conductor window energy & top-shell physical twin differences on `[1, 2^k)`."""
        eff_k = max(2, min(b_len - 2, int(k_win)))
        half_mod = 1 << (b_len - 1)
        odd_rs = tuple(range(1, 1 << eff_k, 2))
        rho = (p_val * p_val) + ((1.0 - p_val) ** 2)
        main_mu = float(len(odd_rs)) * ((2.0 * p_val - 1.0) ** 2) * (rho ** (b_len - 1))

        def _eval_r(r_v: int) -> Tuple[int, float, float]:
            e_r = abs(exact_mu_single_r(b_len, r_v, p_val=p_val)) ** 2
            e_twin = abs(exact_mu_single_r(b_len, r_v + half_mod, p_val=p_val)) ** 2
            cof_a = r_v // (3 ** v3(r_v))
            return (cof_a, e_r, e_r - e_twin)

        evals = tuple(map(_eval_r, odd_rs))
        win_l2 = sum(map(lambda item: item[1], evals))
        s_tot = 0.5 * sum(map(lambda item: item[2], evals))
        l1_tot = 0.5 * sum(map(lambda item: abs(item[2]), evals))
        off_items = tuple(filter(lambda item: item[0] > 1, evals))
        s_off = 0.5 * sum(map(lambda item: item[2], off_items))
        l1_off = 0.5 * sum(map(lambda item: abs(item[2]), off_items))
        return {
            "B": b_len,
            "k": eff_k,
            "n_odd_r": len(odd_rs),
            "s_phys_tot_raw": s_tot,
            "win_over_main": round(win_l2 / max(1e-300, main_mu), 6),
            "s_phys_tot_over_main": round(s_tot / max(1e-300, main_mu), 6),
            "l1_phys_tot_over_main": round(l1_tot / max(1e-300, main_mu), 6),
            "s_phys_off_over_main": round(s_off / max(1e-300, main_mu), 6),
            "l1_phys_off_over_main": round(l1_off / max(1e-300, main_mu), 6),
        }


@dataclass(frozen=True)
class PolynomialJetEngine:
    """Arbitrary-order (`s >= 0`) integer Hasse-Schmidt directional jet & dual-domain rank engine."""

    @staticmethod
    def monomial_exponents(n_vars: int, max_deg: int) -> Tuple[Tuple[int, ...], ...]:
        """Return degree-ordered exponent tuples `(e_0, ..., e_{n-1})` with `sum(e) <= max_deg`."""
        raw = tuple(
            filter(
                lambda exps: sum(exps) <= max_deg,
                product(range(max_deg + 1), repeat=n_vars),
            )
        )
        return tuple(sorted(raw, key=lambda e_tup: (sum(e_tup), e_tup)))

    @staticmethod
    def eval_monomial(point: Sequence[int], exps: Sequence[int]) -> int:
        """Evaluate `prod_i point[i]^exps[i]` in exact arbitrary-precision integers."""
        return int(reduce(operator.mul, starmap(pow, zip(point, exps)), 1))

    @staticmethod
    def eval_directional_hasse(
        point: Sequence[int],
        direction: Sequence[int],
        exps: Sequence[int],
        order: int,
    ) -> int:
        """Return exact integer Hasse-Schmidt jet `[T^order] prod_i (point_i + direction_i * T)^{e_i}`."""
        ord_s = int(order)
        if ord_s < 0:
            return 0
        if ord_s == 0:
            return PolynomialJetEngine.eval_monomial(point, exps)
        if ord_s > sum(exps):
            return 0

        def _factor_poly(x_v_e: Tuple[int, int, int]) -> Tuple[int, ...]:
            x_i, v_i, e_i = x_v_e
            k_hi = min(ord_s, e_i)
            return tuple(
                map(
                    lambda k_v: math.comb(e_i, k_v) * pow(x_i, e_i - k_v) * pow(v_i, k_v),
                    range(k_hi + 1),
                )
            ) + (0,) * (ord_s - k_hi)

        def _convolve_trunc(poly_a: Tuple[int, ...], poly_b: Tuple[int, ...]) -> Tuple[int, ...]:
            return tuple(
                map(
                    lambda deg_m: sum(
                        map(lambda j_v: poly_a[j_v] * poly_b[deg_m - j_v], range(deg_m + 1))
                    ),
                    range(ord_s + 1),
                )
            )

        init_poly = (1,) + (0,) * ord_s
        factors = map(_factor_poly, zip(map(int, point), map(int, direction), map(int, exps)))
        return int(reduce(_convolve_trunc, factors, init_poly)[ord_s])

    @classmethod
    def build_jet_matrix(
        cls,
        points_with_dirs: Sequence[Tuple[Sequence[int], Sequence[int]]],
        monos: Tuple[Tuple[int, ...], ...],
        jet_multiplicity: int,
    ) -> Tuple[Tuple[int, ...], ...]:
        """Build `(len(points) * jet_multiplicity) x len(monos)` Hasse-Schmidt jet matrix."""
        mult_s = max(1, int(jet_multiplicity))

        def _rows_for_point(pd: Tuple[Sequence[int], Sequence[int]]) -> Tuple[Tuple[int, ...], ...]:
            pt, dv = pd
            return tuple(
                map(
                    lambda ord_k: tuple(
                        map(lambda ex: cls.eval_directional_hasse(pt, dv, ex, ord_k), monos)
                    ),
                    range(mult_s),
                )
            )

        return tuple(chain.from_iterable(map(_rows_for_point, points_with_dirs)))

    @staticmethod
    def rank_and_valuation_profile(
        rows: Tuple[Tuple[int, ...], ...],
        n_cols: int,
    ) -> Dict[str, object]:
        """Return `(rank_qq, rank_f2, rank_f3, rank_deficit, minor_v2, minor_v3)` dual-interpreter safely."""
        n_rows = len(rows)
        max_rk = min(n_rows, n_cols)
        if max_rk == 0:
            return {
                "n_rows": n_rows,
                "n_cols": n_cols,
                "rank_qq": 0,
                "rank_f2": 0,
                "rank_f3": 0,
                "rank_deficit_qq": 0,
                "minor_v2": 0,
                "minor_v3": 0,
            }
        if HAS_SYMPY and DomainMatrix is not None:
            def _to_dm(dom: object, conv_fn: object) -> object:
                sparse = dict(
                    enumerate(
                        map(
                            lambda r_tup: dict(
                                filter(lambda kv: kv[1] != 0, enumerate(map(conv_fn, r_tup)))
                            ),
                            rows,
                        )
                    )
                )
                return DomainMatrix(sparse, (n_rows, n_cols), dom)

            rk_q = int(_to_dm(QQ, lambda x: QQ(x)).rank())
            rk_2 = int(_to_dm(GF(2), lambda x: GF(2)(x % 2)).rank())
            rk_3 = int(_to_dm(GF(3), lambda x: GF(3)(x % 3)).rank())
        else:
            rk_q, _, _ = rref_rank_mod_or_frac(rows, n_cols, None)
            rk_2, _, _ = rref_rank_mod_or_frac(rows, n_cols, 2)
            rk_3, _, _ = rref_rank_mod_or_frac(rows, n_cols, 3)

        sq_dim = min(max_rk, rk_q, 8)
        minor_v2 = 0
        minor_v3 = 0
        if sq_dim > 0:
            _, piv_cols, _ = rref_rank_mod_or_frac(rows[: min(n_rows, 20)], n_cols, None)
            use_cols = piv_cols[:sq_dim]
            if len(use_cols) == sq_dim:
                col_sub = tuple(
                    map(lambda r_tup: tuple(map(lambda c_i: r_tup[c_i], use_cols)), rows[: min(n_rows, 20)])
                )
                trans = tuple(
                    map(lambda c_j: tuple(map(lambda r_sub: r_sub[c_j], col_sub)), range(sq_dim))
                )
                _, piv_rows, _ = rref_rank_mod_or_frac(trans, len(col_sub), None)
                if len(piv_rows) >= sq_dim:
                    sq_mat = tuple(map(lambda r_i: col_sub[r_i], piv_rows[:sq_dim]))
                    det_abs = abs(exact_det_int_fallback(sq_mat))
                    if det_abs > 0:
                        minor_v2 = v2(det_abs)
                        minor_v3 = v3(det_abs)

        return {
            "n_rows": n_rows,
            "n_cols": n_cols,
            "rank_qq": rk_q,
            "rank_f2": rk_2,
            "rank_f3": rk_3,
            "rank_deficit_qq": max_rk - rk_q,
            "minor_v2": minor_v2,
            "minor_v3": minor_v3,
        }


@dataclass(frozen=True)
class SingleSliceMellinClearanceSolver:
    """Unified calculator for `#593`, `#595` single-slice `L^4`, and `g_4 = 0` unsigned CS ceilings."""

    p0: float = LOG2_DIV_LOG3
    grid: int = 2000

    def solve_slice_alpha(self, delta: float, use_g4: bool = True) -> float:
        """Solve unconditional single-slice `L^4` clearance fraction `alpha_H(delta)` loop-free."""
        h2_p0 = binary_entropy(self.p0)

        def _max_lhs(alpha: float) -> float:
            def _eval_idx(i_val: int) -> float:
                s_val = float(i_val) / float(self.grid)
                t_val = (self.p0 - alpha * s_val) / (1.0 - alpha) if alpha < 1.0 else self.p0
                if not (0.0 < t_val < 1.0):
                    return -1e9
                g4_val = math.log2(1.0 + ((2.0 * s_val - 1.0) ** 4)) if use_g4 else 0.0
                return (
                    (1.0 - alpha) * binary_entropy(t_val)
                    + 2.0 * alpha * binary_entropy(s_val)
                    + 0.5 * alpha * g4_val
                    + 0.5 * delta
                )

            return max(map(_eval_idx, range(1, self.grid)))

        def _bisect(bounds: Tuple[float, float], _step: int) -> Tuple[float, float]:
            lo_v, hi_v = bounds
            mid = 0.5 * (lo_v + hi_v)
            return (mid, hi_v) if _max_lhs(mid) < (2.0 * h2_p0) else (lo_v, mid)

        return reduce(_bisect, range(45), (0.01, 0.99999))[0]

    def summary_at_delta(self, delta: float = 0.06) -> Dict[str, float]:
        """Return `#593`, `#595`, and `g_4 = 0` unsigned CS ceiling benchmarks at `delta`."""
        q0 = 1.0 - self.p0
        rho = (self.p0 * self.p0) + (q0 * q0)
        log2_rho = math.log2(rho)
        log2_c4 = math.log2(1.0 + ((2.0 * self.p0 - 1.0) ** 4))
        a593_mu, a593_v = mellin_alpha_crit(delta, p_val=self.p0)
        a595_mu = (-log2_rho - 0.5 * delta) / (-log2_rho + 0.5 * log2_c4)
        ceil_mu = (-log2_rho - 0.5 * delta) / (-log2_rho)
        a595_h = self.solve_slice_alpha(delta, use_g4=True)
        ceil_h = self.solve_slice_alpha(delta, use_g4=False)
        headroom = (a595_h - a593_v) / max(1e-12, ceil_h - a593_v)
        return {
            "delta": round(float(delta), 5),
            "alpha_593_mu": round(a593_mu, 5),
            "alpha_593_V": round(a593_v, 5),
            "alpha_595_mu_l4": round(a595_mu, 5),
            "alpha_595_slice_l4": round(a595_h, 5),
            "unsigned_cs_ceiling_mu_g4_0": round(ceil_mu, 5),
            "unsigned_cs_ceiling_slice_g4_0": round(ceil_h, 5),
            "unsigned_headroom_exhausted": round(headroom, 5),
        }


__all__ = [
    "AlignedRunPairChain",
    "PolynomialJetEngine",
    "RankPositionSliceDP",
    "RunPairChainExtractor",
    "SingleSliceMellinClearanceSolver",
    "default_champion_foil_specs",
    "eval_monomial",
    "extract_general_run_pairs",
    "monomial_exponents",
    "orbit_parity_bits",
    "s_free_cofactor",
]

# APAF Bioinformatics | post598_algebra_primitives.py | Approved | 2026-12-20
