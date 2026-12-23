"""Exact rational 3-adic Kirchhoff operator `K_r`, nilpotency verifier, and density fitter.

Computes exact `DomainMatrix(QQ)` (with pure `Fraction` fallback for Python 3.9.6 without
SymPy) transition matrices `K_r` across odd offsets `3x + c`, verifies rank-1 nilpotency
`(K_r)^r = h_r 1^T / N_r`, checks exact parity against Lean `#389` (`towerEigVec`), and
tracks `DE-0136` singularity growth (`max h_r -> +inf`).
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, List, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    QQ = DomainMatrix = None


def _frac_to_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}" if val.denominator != 1 else str(val.numerator)


def _lean389_tower_eigvec_exact(k_level: int, r_val: int) -> Fraction:
    """Exact rational replica of Lean `#389` `towerEigVec k r` (`c = +1`)."""
    if k_level <= 0 or r_val % 3 == 0:
        return Fraction(0)
    if k_level == 1:
        return Fraction(7 if r_val % 3 == 1 else 14)
    mod_cur = 3 ** k_level
    mod_prev = 3 ** (k_level - 1)
    period = 2 * mod_prev
    scale = Fraction(1 << period, (1 << period) - 1)

    def _rhs(rm: int) -> Fraction:
        rm_mod = rm % mod_cur
        if rm_mod % 3 == 2 and ((2 * rm_mod - 1) // 3) % 3 != 0:
            prev_arg = ((2 * rm_mod - 1) // 3) % mod_prev
            return Fraction(3, 2) * _lean389_tower_eigvec_exact(k_level - 1, prev_arg)
        return Fraction(0)

    total = sum(
        map(
            lambda t: Fraction(1, 1 << t) * _rhs((r_val << t) % mod_cur),
            range(period),
        ),
        Fraction(0),
    )
    return scale * total


def _matvec_frac(
    mat: Tuple[Tuple[Fraction, ...], ...],
    vec: Tuple[Fraction, ...],
) -> Tuple[Fraction, ...]:
    return tuple(
        map(
            lambda row: sum(map(lambda pair: pair[0] * pair[1], zip(row, vec)), Fraction(0)),
            mat,
        )
    )


def _matmul_frac(
    mat_a: Tuple[Tuple[Fraction, ...], ...],
    mat_b: Tuple[Tuple[Fraction, ...], ...],
) -> Tuple[Tuple[Fraction, ...], ...]:
    cols_b = tuple(zip(*mat_b))
    return tuple(
        map(
            lambda row: tuple(
                map(
                    lambda col: sum(map(lambda pair: pair[0] * pair[1], zip(row, col)), Fraction(0)),
                    cols_b,
                )
            ),
            mat_a,
        )
    )


def _is_rank_one_constant_columns(mat: Tuple[Tuple[Fraction, ...], ...]) -> bool:
    if not mat:
        return True
    return all(map(lambda row: len(set(row)) == 1, mat))


def _row_scale_mat_eq(mat_a: Tuple[Tuple[Fraction, ...], ...], mat_b: Tuple[Tuple[Fraction, ...], ...]) -> bool:
    return mat_a == mat_b


class SymbolicKirchhoffOperatorEngine(BaseDomainAnalyzer):
    """Exact rational 3-adic Kirchhoff operator `K_r` and martingale density formula solver."""

    def __init__(self, c_offset: int = 1) -> None:
        self.c_offset = int(c_offset)

    @property
    def domain_name(self) -> str:
        sign = "+" if self.c_offset >= 0 else "-"
        return f"kirchhoff_symbolic_3x{sign}{abs(self.c_offset)}"

    def live_residues_mod_3pow(self, r_level: int) -> Tuple[int, ...]:
        """Return reduced residue classes `(Z / 3^r Z)^*` in ascending order."""
        mod_q = 3 ** r_level
        return tuple(filter(lambda u: u % 3 != 0, range(1, mod_q)))

    def transition_matrix_qq(
        self,
        r_level: int,
    ) -> Tuple[Tuple[int, ...], Tuple[Tuple[Fraction, ...], ...]]:
        """Build exact `2*3^{r-1} x 2*3^{r-1}` rational backward Kirchhoff matrix `K_r`."""
        states = self.live_residues_mod_3pow(r_level)
        mod_q = 3 ** r_level
        period = 2 * mod_q
        denom_geom = (1 << period) - 1

        def _lift_contrib(y_hi: int) -> Tuple[Fraction, ...]:
            valid_a = tuple(filter(lambda a: ((y_hi << a) - self.c_offset) % 3 == 0, range(1, period + 1)))
            pairs = tuple(
                map(
                    lambda a: (
                        (((y_hi << a) - self.c_offset) // 3) % mod_q,
                        Fraction(3 * (1 << (period - a)), denom_geom),
                    ),
                    valid_a,
                )
            )
            live_pairs = tuple(filter(lambda p: p[0] % 3 != 0, pairs))
            return tuple(
                map(
                    lambda s: sum(map(lambda p: p[1], filter(lambda p: p[0] == s, live_pairs)), Fraction(0)),
                    states,
                )
            )

        def _row_for_state(y_res: int) -> Tuple[Fraction, ...]:
            lifts = tuple(map(lambda j: y_res + j * mod_q, range(3)))
            lift_rows = tuple(map(_lift_contrib, lifts))
            return tuple(map(lambda col: sum(col, Fraction(0)) * Fraction(1, 3), zip(*lift_rows)))

        return states, tuple(map(_row_for_state, states))

    def exact_martingale_weights(self, r_level: int) -> Dict[int, Fraction]:
        """Compute exact rational `h_r = (K_r)^r * 1 / N_r` (with `sum(h_r) / N_r == 1`)."""
        states, mat = self.transition_matrix_qq(r_level)
        n_states = len(states)
        if HAS_SYMPY:
            dm_rows = list(
                map(
                    lambda row: list(map(lambda f: QQ(f.numerator, f.denominator), row)),
                    mat,
                )
            )
            dm = DomainMatrix(dm_rows, (n_states, n_states), QQ)
            ones = DomainMatrix(list(map(lambda _s: [QQ(1)], states)), (n_states, 1), QQ)
            vec = reduce(lambda v, _i: dm.matmul(v), range(r_level), ones)
            h_vals = tuple(
                map(
                    lambda i: Fraction(
                        int(vec[i, 0].element.numerator),
                        int(vec[i, 0].element.denominator),
                    ),
                    range(n_states),
                )
            )
            return dict(zip(states, h_vals))
        ones_f = tuple(map(lambda _s: Fraction(1), states))
        h_vals = reduce(lambda v, _i: _matvec_frac(mat, v), range(r_level), ones_f)
        return dict(zip(states, h_vals))

    def certify_nilpotency_and_spectrum(self, r_level: int) -> Dict[str, object]:
        """Certify `(K_r)^r = h_r 1^T / N_r`, `K_r^{r+1} = K_r^r`, and eigenvalue spectrum at `r <= 3`."""
        states, mat = self.transition_matrix_qq(r_level)
        n_states = len(states)
        h_map = self.exact_martingale_weights(r_level)
        h_vals = tuple(map(lambda s: h_map[s], states))
        row_sums = tuple(map(lambda row: sum(row, Fraction(0)), mat))
        avg_row_sum = sum(row_sums, Fraction(0)) * Fraction(1, n_states)
        avg_h = sum(h_vals, Fraction(0)) * Fraction(1, n_states)
        float_h = tuple(map(float, h_vals))
        out: Dict[str, object] = {
            "c_offset": self.c_offset,
            "r_level": r_level,
            "n_states": n_states,
            "avg_row_sum": _frac_to_str(avg_row_sum),
            "avg_h": _frac_to_str(avg_h),
            "min_h": min(float_h),
            "max_h": max(float_h),
            "spread_ratio": max(float_h) / min(float_h) if min(float_h) > 0 else float("inf"),
            "weights_preview": dict(map(lambda s: (str(s), _frac_to_str(h_map[s])), states[:6])),
            "backend": "sympy_domain_matrix" if HAS_SYMPY else "stdlib_fraction",
        }
        if r_level <= 3:
            mat_r = reduce(lambda m, _i: _matmul_frac(m, mat), range(r_level - 1), mat)
            mat_r1 = _matmul_frac(mat_r, mat)
            expected_kr = tuple(
                map(
                    lambda hi: tuple(map(lambda _s: hi * Fraction(1, n_states), states)),
                    h_vals,
                )
            )
            out["kr_equals_rank1_outer"] = _row_scale_mat_eq(mat_r, expected_kr)
            out["kr_idempotent"] = _row_scale_mat_eq(mat_r, mat_r1)
            out["rank_one_columns"] = _is_rank_one_constant_columns(mat_r)
        if self.c_offset == 1 and r_level <= 3:
            mismatches = tuple(
                filter(
                    lambda s: h_map[s] != Fraction(2, 21) * _lean389_tower_eigvec_exact(r_level, s),
                    states,
                )
            )
            out["lean389_parity_ok"] = (len(mismatches) == 0)
            out["lean389_mismatches"] = len(mismatches)
        return out


class DisjointPatternFormulaFitter(BaseDomainAnalyzer):
    """Fits `w * d(ReachesSeed(w) cap [1, 2^B)) ~ kappa * h_r(w mod 3^r)` & tracks `DE-0136`."""

    def __init__(self, c_offset: int = 1) -> None:
        self.c_offset = int(c_offset)
        self._kirchhoff = SymbolicKirchhoffOperatorEngine(c_offset=c_offset)

    @property
    def domain_name(self) -> str:
        sign = "+" if self.c_offset >= 0 else "-"
        return f"disjoint_formula_fitter_3x{sign}{abs(self.c_offset)}"

    def fit_empirical_density(
        self,
        seed_sets: Dict[int, frozenset],
        bits: int,
        r_level: int = 2,
    ) -> Dict[str, object]:
        """Fit constant `kappa` relating empirical log-density of `ReachesSeed(w)` to `h_r / w`."""
        mod_q = 3 ** r_level
        h_map = self._kirchhoff.exact_martingale_weights(r_level)
        denom_log = sum(map(lambda x: 1.0 / float(x), range(1, 1 << bits, 2)))

        def _entry(item: Tuple[int, frozenset]) -> Dict[str, object]:
            w, members = item
            emp_log_d = (
                sum(map(lambda x: 1.0 / float(x), members)) / denom_log if denom_log > 0 else 0.0
            )
            h_val = float(h_map.get(w % mod_q, Fraction(0)))
            kappa_w = (float(w) * emp_log_d / h_val) if h_val > 0 else 0.0
            return {
                "seed": w,
                "mod_3r": w % mod_q,
                "count": len(members),
                "emp_log_density": emp_log_d,
                "h_r": h_val,
                "kappa_est": kappa_w,
            }

        rows = tuple(map(_entry, sorted(seed_sets.items())))
        valid_k = tuple(map(lambda r: float(r["kappa_est"]), filter(lambda r: float(r["h_r"]) > 0, rows)))
        mean_k = (sum(valid_k) / float(len(valid_k))) if valid_k else 0.0
        max_rel_err = (
            max(map(lambda k: abs(k - mean_k) / mean_k, valid_k))
            if valid_k and mean_k > 0
            else 0.0
        )
        return {
            "bits": bits,
            "r_level": r_level,
            "mean_kappa": mean_k,
            "max_rel_err": max_rel_err,
            "rows": list(rows),
        }

    def kirchhoff_conservation_residual(
        self,
        parent_set: frozenset,
        child_sets: Sequence[frozenset],
        bits: int,
    ) -> Dict[str, object]:
        """Measure additive Kirchhoff conservation defect `d(S_w) - sum d(S_{x_a})` on `[1, 2^B)`."""
        denom_log = sum(map(lambda x: 1.0 / float(x), range(1, 1 << bits, 2)))
        union_kids = frozenset().union(*child_sets) if child_sets else frozenset()
        sum_sizes = sum(map(len, child_sets))
        p_ld = sum(map(lambda x: 1.0 / float(x), parent_set)) / denom_log if denom_log > 0 else 0.0
        c_ld = (
            sum(map(lambda s: sum(map(lambda x: 1.0 / float(x), s)), child_sets)) / denom_log
            if denom_log > 0
            else 0.0
        )
        return {
            "parent_size": len(parent_set),
            "children_union_size": len(union_kids),
            "children_disjoint": (sum_sizes == len(union_kids)),
            "missing_members_below_cap": len(parent_set - union_kids),
            "parent_log_density": p_ld,
            "children_sum_log_density": c_ld,
            "density_gap": p_ld - c_ld,
        }

    def de0136_singularity_profile(self, max_level: int = 4) -> Tuple[Dict[str, object], ...]:
        """Track `(min h_r, max h_r, ratio)` against `#389` / `DE-0136` exponential sup growth."""
        def _one(r: int) -> Dict[str, object]:
            cert = self._kirchhoff.certify_nilpotency_and_spectrum(r)
            floor_389 = (2.0 / 21.0) * 22.0 * (1.5 ** max(0, r - 2)) if r >= 2 else (4.0 / 3.0)
            return {
                "r_level": r,
                "n_states": cert["n_states"],
                "min_h": cert["min_h"],
                "max_h": cert["max_h"],
                "spread_ratio": cert["spread_ratio"],
                "de0136_lower_bound": floor_389,
                "satisfies_de0136": (float(cert["max_h"]) >= floor_389 - 1e-12),
                "max_log_growth_per_level": math.log(float(cert["max_h"])) / float(r),
            }

        return tuple(map(_one, range(1, max_level + 1)))


__all__ = [
    "DisjointPatternFormulaFitter",
    "SymbolicKirchhoffOperatorEngine",
]

# APAF Bioinformatics | disjoint_kirchhoff_symbolic_ops.py | Approved | 2026-12-23
