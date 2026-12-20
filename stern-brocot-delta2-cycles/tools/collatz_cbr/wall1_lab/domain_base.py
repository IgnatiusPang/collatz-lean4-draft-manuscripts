"""Zero-cycle root OOP hierarchy and exact linear-algebra / carry-sum primitives for `wall1_lab/`.

Kept strictly free of imports from `grid2d.py`, `fourier_2adic.py`, `math_primitives.py`,
and `adelic_tree_*` so every foundation analyser and probe can inherit from
`BaseDomainAnalyzer` with zero circular imports.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import product, starmap
import operator
from typing import Dict, Optional, Sequence, Tuple

from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    QQ = DomainMatrix = None


class BaseDomainAnalyzer(ABC):
    """Root abstract base class shared by all `wall1_lab/` domain analysers and engines."""

    @property
    @abstractmethod
    def domain_name(self) -> str:
        """Canonical identifier for this mathematical domain analyser."""

    def summarize(self) -> Dict[str, object]:
        """Return a minimal structured identity summary for this analyser."""
        return {"domain": self.domain_name, "analyzer": type(self).__name__}


def word_c_step(word_c_cur: int, bit_val: int, t_idx: int, a_val: int = 3) -> int:
    """Exact affine shortcut carry-sum recurrence matching Lean `wordC`."""
    return (a_val * word_c_cur + (1 << t_idx)) if bit_val == 1 else word_c_cur


def word_c_from_bits(bits: Sequence[int], a_val: int = 3) -> int:
    """Evaluate exact shortcut carry sum `wordC` over a `0/1` parity bit sequence."""
    return int(
        reduce(
            lambda acc, tb: word_c_step(acc, tb[1], tb[0], a_val),
            enumerate(bits),
            0,
        )
    )


def mark_complex_slot(buf: list, slot: int, weight: complex = 1.0 + 0.0j) -> list:
    """Accumulate `weight` into `buf[slot]` functionally for use inside `functools.reduce`."""
    buf[slot] += weight
    return buf


def rref_rank_mod_or_frac(
    rows: Tuple[Tuple[int, ...], ...],
    n_cols: int,
    mod_p: Optional[int] = None,
) -> Tuple[int, Tuple[int, ...], Fraction]:
    """Loop-free Gaussian elimination returning `(rank, pivot_cols, det_proxy)`."""
    if not rows or n_cols == 0:
        return (0, (), Fraction(1, 1))
    n_rows = len(rows)
    if mod_p is None:
        init_mat: Tuple[Tuple[object, ...], ...] = tuple(map(lambda r: tuple(map(Fraction, r)), rows))
    else:
        init_mat = tuple(map(lambda r: tuple(map(lambda x: x % mod_p, r)), rows))

    def _step(
        state: Tuple[Tuple[Tuple[object, ...], ...], Tuple[int, ...], int],
        col: int,
    ) -> Tuple[Tuple[Tuple[object, ...], ...], Tuple[int, ...], int]:
        mat, pcols, rank = state
        if rank >= n_rows:
            return state
        piv_idx = next(filter(lambda r: mat[r][col] != 0, range(rank, n_rows)), None)
        if piv_idx is None:
            return state
        swapped = (
            mat
            if piv_idx == rank
            else tuple(
                map(
                    lambda i: mat[piv_idx] if i == rank else (mat[rank] if i == piv_idx else mat[i]),
                    range(n_rows),
                )
            )
        )
        piv_row = swapped[rank]
        piv_val = piv_row[col]
        if mod_p is None:
            norm_row: Tuple[object, ...] = tuple(map(lambda x: x / piv_val, piv_row))  # type: ignore[operator]
        else:
            inv_p = pow(int(piv_val), -1, mod_p)  # type: ignore[arg-type]
            norm_row = tuple(map(lambda x: (int(x) * inv_p) % mod_p, piv_row))  # type: ignore[arg-type]

        def _elim(idx: int) -> Tuple[object, ...]:
            if idx == rank:
                return norm_row
            row_i = swapped[idx]
            fac = row_i[col]
            if fac == 0:
                return row_i
            if mod_p is None:
                return tuple(map(lambda ab: ab[0] - fac * ab[1], zip(row_i, norm_row)))  # type: ignore[operator]
            return tuple(
                map(lambda ab: (int(ab[0]) - int(fac) * int(ab[1])) % mod_p, zip(row_i, norm_row))  # type: ignore[arg-type]
            )

        return (tuple(map(_elim, range(n_rows))), pcols + (col,), rank + 1)

    _final_mat, piv_cols, rank = reduce(_step, range(n_cols), (init_mat, (), 0))
    return (rank, piv_cols, Fraction(1, 1))


def monomial_exponents(n_vars: int, max_deg: int) -> Tuple[Tuple[int, ...], ...]:
    """Return sorted exponent tuples of total degree `<= max_deg` in `n_vars` variables."""
    raw = tuple(
        filter(
            lambda exps: sum(exps) <= max_deg,
            product(range(max_deg + 1), repeat=n_vars),
        )
    )
    return tuple(sorted(raw, key=lambda e: (sum(e), e)))


def eval_monomial(pt: Sequence[int], exps: Sequence[int]) -> int:
    """Evaluate exact integer monomial `prod_i pt[i] ** exps[i]`."""
    return int(reduce(operator.mul, starmap(pow, zip(pt, exps)), 1))


def exact_det_int_fallback(sq_rows: Tuple[Tuple[int, ...], ...]) -> int:
    """Loop-free exact integer determinant via `Fraction` elimination."""
    n_dim = len(sq_rows)
    if n_dim == 0:
        return 1
    init_mat = tuple(map(lambda r: tuple(map(Fraction, r)), sq_rows))

    def _step(
        state: Tuple[Tuple[Tuple[Fraction, ...], ...], Fraction],
        col: int,
    ) -> Tuple[Tuple[Tuple[Fraction, ...], ...], Fraction]:
        mat, det_acc = state
        if det_acc == 0:
            return state
        piv_idx = next(filter(lambda r: mat[r][col] != 0, range(col, n_dim)), None)
        if piv_idx is None:
            return (mat, Fraction(0, 1))
        sign = Fraction(1, 1) if piv_idx == col else Fraction(-1, 1)
        swapped = (
            mat
            if piv_idx == col
            else tuple(
                map(
                    lambda i: mat[piv_idx] if i == col else (mat[col] if i == piv_idx else mat[i]),
                    range(n_dim),
                )
            )
        )
        piv_row = swapped[col]
        piv_val = piv_row[col]
        new_det = det_acc * sign * piv_val

        def _elim(idx: int) -> Tuple[Fraction, ...]:
            if idx <= col:
                return swapped[idx]
            row_i = swapped[idx]
            fac = row_i[col] / piv_val
            if fac == 0:
                return row_i
            return tuple(map(lambda ab: ab[0] - fac * ab[1], zip(row_i, piv_row)))

        return (tuple(map(_elim, range(n_dim))), new_det)

    _, det_f = reduce(_step, range(n_dim), (init_mat, Fraction(1, 1)))
    return int(det_f.numerator // det_f.denominator)


def rank_q_and_f101(
    rows: Tuple[Tuple[int, ...], ...],
    n_cols: int,
) -> Tuple[int, int, str]:
    """Compute exact matrix rank over `Q` (SymPy `DomainMatrix` or `Fraction` fallback) & `F_101`."""
    if not rows or n_cols == 0:
        return (0, 0, "empty")
    rk_f101, _pcols, _det = rref_rank_mod_or_frac(rows, n_cols, mod_p=101)
    if HAS_SYMPY and DomainMatrix is not None and QQ is not None:
        dm_rows = list(map(lambda r: list(map(lambda v: QQ(int(v)), r)), rows))
        rk_q = int(DomainMatrix(dm_rows, (len(rows), n_cols), QQ).rank())
        return (rk_q, int(rk_f101), "sympy_domain_matrix_qq")
    rk_q_fb, _pcols_q, _det_q = rref_rank_mod_or_frac(rows, n_cols, mod_p=None)
    return (int(rk_q_fb), int(rk_f101), "stdlib_fraction_rref")


def _dot_frac(u_vec: Tuple[Fraction, ...], v_vec: Tuple[Fraction, ...]) -> Fraction:
    """Exact inner product over `Q` without imperative loops."""
    return sum(map(operator.mul, u_vec, v_vec), Fraction(0, 1))


def _round_nearest_int_frac(val: Fraction) -> int:
    """Exact round-half-away-from-zero integer rounding for a `Fraction`."""
    num, den = val.numerator, val.denominator
    if num >= 0:
        return int((2 * num + den) // (2 * den))
    return -int((2 * (-num) + den) // (2 * den))


def gram_schmidt_exact_frac(
    basis: Sequence[Sequence[int]],
) -> Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[Tuple[Fraction, ...], ...], Tuple[Fraction, ...]]:
    """Exact loop-free `Fraction` Gram-Schmidt orthogonalisation returning `(b_star, mu, norm_sq)`."""
    if not basis:
        return ((), (), ())
    b_rows = tuple(map(lambda row: tuple(map(Fraction, row)), basis))
    cols = len(b_rows[0])
    n_rows = len(b_rows)
    zero_f = Fraction(0, 1)

    def _step(
        state: Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[Tuple[Fraction, ...], ...], Tuple[Fraction, ...]],
        idx: int,
    ) -> Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[Tuple[Fraction, ...], ...], Tuple[Fraction, ...]]:
        b_stars, mus, nsqs = state
        cur_b = b_rows[idx]
        mu_prev = tuple(
            map(
                lambda j: (_dot_frac(cur_b, b_stars[j]) / nsqs[j]) if nsqs[j] != zero_f else zero_f,
                range(idx),
            )
        )

        def _subtract(vec: Tuple[Fraction, ...], j: int) -> Tuple[Fraction, ...]:
            c_mu = mu_prev[j]
            if c_mu == zero_f:
                return vec
            bs_j = b_stars[j]
            return tuple(map(lambda k: vec[k] - c_mu * bs_j[k], range(cols)))

        orth = reduce(_subtract, range(idx), cur_b)
        nsq = _dot_frac(orth, orth)
        mu_full = mu_prev + tuple(map(lambda _k: zero_f, range(n_rows - idx)))
        return (b_stars + (orth,), mus + (mu_full,), nsqs + (nsq,))

    return reduce(_step, range(n_rows), ((), (), ()))


def babai_nearest_plane_exact(
    reduced_basis: Sequence[Sequence[int]],
    target: Sequence[int],
) -> Tuple[Tuple[int, ...], Tuple[int, ...], int, Tuple[int, ...]]:
    """Exact loop-free Babai nearest-plane CVP returning `(nearest, residual, res_norm_sq, coeffs)`."""
    if not reduced_basis:
        tgt = tuple(map(int, target))
        zeros = tuple(map(lambda _x: 0, tgt))
        return (zeros, tgt, sum(map(lambda x: x * x, tgt)), ())
    b_int = tuple(map(lambda row: tuple(map(int, row)), reduced_basis))
    tgt_int = tuple(map(int, target))
    cols = len(tgt_int)
    n_rows = len(b_int)
    b_stars, _mus, nsqs = gram_schmidt_exact_frac(b_int)
    zero_f = Fraction(0, 1)

    def _bwd(
        state: Tuple[Tuple[Fraction, ...], Tuple[int, ...]],
        idx: int,
    ) -> Tuple[Tuple[Fraction, ...], Tuple[int, ...]]:
        rem_vec, coeffs_rev = state
        nsq = nsqs[idx]
        coeff = _round_nearest_int_frac(_dot_frac(rem_vec, b_stars[idx]) / nsq) if nsq != zero_f else 0
        row_i = b_int[idx]
        nxt_rem = (
            rem_vec
            if coeff == 0
            else tuple(map(lambda k: rem_vec[k] - Fraction(coeff * row_i[k], 1), range(cols)))
        )
        return (nxt_rem, (coeff,) + coeffs_rev)

    init_rem = tuple(map(Fraction, tgt_int))
    _final_rem, coeffs = reduce(_bwd, range(n_rows - 1, -1, -1), (init_rem, ()))
    nearest = tuple(
        map(
            lambda k: sum(map(lambda i: coeffs[i] * b_int[i][k], range(n_rows))),
            range(cols),
        )
    )
    residual = tuple(map(lambda k: tgt_int[k] - nearest[k], range(cols)))
    res_norm_sq = sum(map(lambda v: v * v, residual))
    return (nearest, residual, int(res_norm_sq), coeffs)


@dataclass(frozen=True)
class ExactLinearAlgebraEngine(BaseDomainAnalyzer):
    """Unified immutable OOP engine for exact `Q`/`F_p` linear algebra and `wordC` evaluation."""

    prime_mod: int = 101

    @property
    def domain_name(self) -> str:
        return "exact_linear_algebra"

    @staticmethod
    def rref_rank(
        rows: Tuple[Tuple[int, ...], ...],
        n_cols: int,
        mod_p: Optional[int] = None,
    ) -> Tuple[int, Tuple[int, ...], Fraction]:
        return rref_rank_mod_or_frac(rows, n_cols, mod_p=mod_p)

    def rank_q_and_mod_p(
        self,
        rows: Tuple[Tuple[int, ...], ...],
        n_cols: int,
    ) -> Tuple[int, int, str]:
        if not rows or n_cols == 0:
            return (0, 0, "empty")
        if self.prime_mod == 101:
            return rank_q_and_f101(rows, n_cols)
        rk_p, _pcols, _det = rref_rank_mod_or_frac(rows, n_cols, mod_p=self.prime_mod)
        if HAS_SYMPY and DomainMatrix is not None and QQ is not None:
            dm_rows = list(map(lambda r: list(map(lambda v: QQ(int(v)), r)), rows))
            return (int(DomainMatrix(dm_rows, (len(rows), n_cols), QQ).rank()), int(rk_p), "sympy_domain_matrix_qq")
        rk_q, _pcols_q, _det_q = rref_rank_mod_or_frac(rows, n_cols, mod_p=None)
        return (int(rk_q), int(rk_p), "stdlib_fraction_rref")

    @staticmethod
    def word_c_step(word_c_cur: int, bit_val: int, t_idx: int, a_val: int = 3) -> int:
        return word_c_step(word_c_cur, bit_val, t_idx, a_val)

    @staticmethod
    def word_c_from_bits(bits: Sequence[int], a_val: int = 3) -> int:
        return word_c_from_bits(bits, a_val)

    @staticmethod
    def mark_complex_slot(buf: list, slot: int, weight: complex = 1.0 + 0.0j) -> list:
        return mark_complex_slot(buf, slot, weight)

    @staticmethod
    def gram_schmidt_exact(
        basis: Sequence[Sequence[int]],
    ) -> Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[Tuple[Fraction, ...], ...], Tuple[Fraction, ...]]:
        return gram_schmidt_exact_frac(basis)

    @staticmethod
    def babai_nearest_plane(
        reduced_basis: Sequence[Sequence[int]],
        target: Sequence[int],
    ) -> Tuple[Tuple[int, ...], Tuple[int, ...], int, Tuple[int, ...]]:
        return babai_nearest_plane_exact(reduced_basis, target)


@dataclass(frozen=True)
class OrderedUnitTerm:
    """Single term `coeff * 3^e * 2^E` in an ordered `{2, 3}`-unit sum."""

    coeff: int
    e: int
    E: int

    def eval_int(self) -> int:
        return self.coeff * (3 ** self.e) * (1 << self.E)


__all__ = [
    "BaseDomainAnalyzer",
    "ExactLinearAlgebraEngine",
    "OrderedUnitTerm",
    "babai_nearest_plane_exact",
    "eval_monomial",
    "exact_det_int_fallback",
    "gram_schmidt_exact_frac",
    "mark_complex_slot",
    "monomial_exponents",
    "rank_q_and_f101",
    "rref_rank_mod_or_frac",
    "word_c_from_bits",
    "word_c_step",
]

# APAF Bioinformatics | domain_base.py | Approved | 2026-12-21
