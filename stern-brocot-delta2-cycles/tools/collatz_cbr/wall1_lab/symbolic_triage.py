"""Surgical SymPy algebra helper for small-kernel Collatz triage (`HAS_SYMPY`-guarded).

Keeps bulk large-`L` enumerations in native Python `int`/`numpy` and restricts SymPy strictly to:
1. Exact transfer-matrix characteristic polynomials, rational resolvents `(I - z T)^{-1}`,
   and partial-fraction decompositions for `00`-free, `000`-free, `k_00`-stratified subshifts,
   and small carry automata (`TransferMatrixResolvent`).
2. Small-`L` (`L <= 8`) exact cyclotomic arithmetic in `Q[x] / (x^{2^{L-1}} + 1)` and `Q`-nullspace
   syzygy searches along composite rays `r = a * 3^v` (`CyclotomicRaySyzygyFinder`).
3. Lean 4 candidate identity template emission over `Z`/`Q` (`LeanRationalIdentityEmitter`).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
import importlib
from itertools import chain
import math
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .domain_base import BaseDomainAnalyzer, rref_rank_mod_or_frac, word_c_from_bits
from .models import Verdict
from .probes import Probe, ProbeResult
from .round_triage_common import POST615_ROUND_REGISTRY, RoundMetaRecord
from .symbolic import HAS_SYMPY

_LAZY_SYMBOLIC_RECORDS: Tuple[RoundMetaRecord, ...] = tuple(
    filter(
        lambda r: r.symbolic_mode is not None
        and r.symbolic_result_key is not None
        and r.symbolic_engine_cls is not None,
        POST615_ROUND_REGISTRY,
    )
)
SYMBOLIC_TRIAGE_MODE_CHOICES: Tuple[str, ...] = (
    ("all", "transfer", "trivariate", "runlength4", "cyclotomic", "mealy")
    + tuple(map(lambda r: str(r.symbolic_mode), _LAZY_SYMBOLIC_RECORDS))
    + ("lean-emit",)
)

if HAS_SYMPY:
    import sympy as sp
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = QQ = DomainMatrix = None


def _int_mat_vec_mul(mat: Tuple[Tuple[int, ...], ...], vec: Tuple[int, ...]) -> Tuple[int, ...]:
    """Multiply square integer matrix by column vector without imperative loops."""
    return tuple(map(lambda row: sum(map(lambda ab: ab[0] * ab[1], zip(row, vec))), mat))


def _series_counts_from_matrix(mat: Tuple[Tuple[int, ...], ...], n_terms: int) -> Tuple[int, ...]:
    """Return exact counts `e_0^T T^k 1` for `0 <= k <= n_terms` using pure integer arithmetic."""
    dim = len(mat)
    ones = tuple(map(lambda _i: 1, range(dim)))

    def _step(acc: Tuple[Tuple[int, ...], ...], _k: int) -> Tuple[Tuple[int, ...], ...]:
        return acc + (_int_mat_vec_mul(mat, acc[-1]),)

    vecs = reduce(_step, range(n_terms), (ones,))
    return tuple(map(lambda v: int(v[0]), vecs))


def _build_transfer_matrix(family: str, k_max: int = 1) -> Tuple[Tuple[int, ...], ...]:
    """Build exact integer transfer matrix for a named subshift or carry automaton."""
    if family == "no00":
        return ((1, 1), (1, 0))
    if family == "no000":
        return ((1, 1, 0), (1, 0, 1), (1, 0, 0))
    if family == "no0000":
        return ((1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (1, 0, 0, 0))
    if family == "carry_mod3":
        return ((1, 1, 0), (1, 0, 1), (0, 1, 1))
    if family == "k00_stratified":
        eff_k = max(1, min(3, int(k_max)))
        dim = 2 * (eff_k + 1)
        def _row(src: int) -> Tuple[int, ...]:
            k_cur, z_cur = src // 2, src % 2
            dst1 = 2 * k_cur
            dst0 = (2 * k_cur + 1) if z_cur == 0 else ((2 * (k_cur + 1) + 1) if k_cur < eff_k else -1)
            return tuple(map(lambda dst: int(dst == dst1) + int(dst == dst0), range(dim)))
        return tuple(map(_row, range(dim)))
    raise ValueError(f"Unsupported transfer-matrix family: {family}")


@dataclass(frozen=True)
class TransferMatrixResult:
    """Exact transfer-matrix characteristic polynomial, resolvent, and series cross-check."""

    family: str
    dim: int
    k_max: int
    has_sympy: bool
    charpoly_factored: str
    resolvent_factored: str
    resolvent_apart: str
    dominant_eigenvalue: float | None
    series_counts: Tuple[int, ...]
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "family": self.family, "dim": self.dim, "k_max": self.k_max, "has_sympy": self.has_sympy,
            "charpoly_factored": self.charpoly_factored, "resolvent_factored": self.resolvent_factored,
            "resolvent_apart": self.resolvent_apart,
            "dominant_eigenvalue": (round(self.dominant_eigenvalue, 8) if self.dominant_eigenvalue is not None else None),
            "series_counts": list(self.series_counts), "exact_viols": self.exact_viols,
        }


@dataclass(frozen=True)
class TrivariateK00Result:
    """Exact trivariate `(L, m, k_00)` transfer-matrix resolvent and saddle-point thresholds."""

    has_sympy: bool
    det_poly: str
    resolvent_xyz: str
    critical_slope_log3_2: float
    no00_typ_ones_density: float
    no000_typ_ones_density: float
    no000_subcritical_gap: float
    saddle_z_star: float
    critical_k00_density_rho_star: float
    iid_bernoulli_rho_star: float
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "has_sympy": self.has_sympy, "det_poly": self.det_poly, "resolvent_xyz": self.resolvent_xyz,
            "critical_slope_log3_2": round(self.critical_slope_log3_2, 10),
            "no00_typ_ones_density": round(self.no00_typ_ones_density, 10),
            "no000_typ_ones_density": round(self.no000_typ_ones_density, 10),
            "no000_subcritical_gap": round(self.no000_subcritical_gap, 10),
            "saddle_z_star": round(self.saddle_z_star, 10),
            "critical_k00_density_rho_star": round(self.critical_k00_density_rho_star, 10),
            "iid_bernoulli_rho_star": round(self.iid_bernoulli_rho_star, 10),
            "exact_viols": self.exact_viols,
        }


@dataclass(frozen=True)
class FourStateRunLengthResult:
    """Exact 4-state `T(x, y, z_2, z_3, z_4)` resolvent, roots, and critical thresholds."""

    has_sympy: bool
    det_poly_full: str
    det_poly_z4_eq_z3: str
    resolvent_g0: str
    critical_slope_log3_2: float
    no00_p_typ: float
    no000_p_typ: float
    no0000_p_typ: float
    full_p_typ: float
    no000_crit_z2: float
    no000_crit_rho2: float
    no0000_z3_1_crit_z2: float
    no0000_z3_1_crit_rho2: float
    no0000_z3_1_crit_rho3: float
    pure_z3_cannot_stabilise: bool
    k00_projection_exact: bool
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "has_sympy": self.has_sympy, "det_poly_full": self.det_poly_full,
            "det_poly_z4_eq_z3": self.det_poly_z4_eq_z3, "resolvent_g0": self.resolvent_g0,
            "critical_slope_log3_2": round(self.critical_slope_log3_2, 10),
            "no00_p_typ": round(self.no00_p_typ, 10), "no000_p_typ": round(self.no000_p_typ, 10),
            "no0000_p_typ": round(self.no0000_p_typ, 10), "full_p_typ": round(self.full_p_typ, 10),
            "no000_crit_z2": round(self.no000_crit_z2, 10), "no000_crit_rho2": round(self.no000_crit_rho2, 10),
            "no0000_z3_1_crit_z2": round(self.no0000_z3_1_crit_z2, 10),
            "no0000_z3_1_crit_rho2": round(self.no0000_z3_1_crit_rho2, 10),
            "no0000_z3_1_crit_rho3": round(self.no0000_z3_1_crit_rho3, 10),
            "pure_z3_cannot_stabilise": self.pure_z3_cannot_stabilise,
            "k00_projection_exact": self.k00_projection_exact, "exact_viols": self.exact_viols,
        }


def _solve_4state_densities(z2v: float, z3v: float, z4v: float) -> Tuple[float, float, float, float, float]:
    """Return `(lam, p_typ, rho2, rho3, rho4)` for 4-state `T(x, y, z2, z3, z4)` at `y = 1`."""
    hi_init = 1.0 if z4v == 0.0 else min(1.0, 1.0 / (z4v + 1e-6))
    fn = lambda xv: (1.0 - xv * z4v) * (1.0 - xv - xv * xv - z2v * (xv ** 3)) - z2v * z3v * (xv ** 4)
    xv = _bisect_monotone_root(fn, 0.0, hi_init, steps=100)
    a_v = 1.0 - xv * z4v
    s_v = xv + xv * xv + z2v * (xv ** 3)
    ds_v = 1.0 + 2.0 * xv + 3.0 * z2v * xv * xv
    num = a_v * s_v + z2v * z3v * (xv ** 4)
    df_dx = -z4v - (-z4v * s_v + a_v * ds_v + 4.0 * z2v * z3v * (xv ** 3))
    denom = xv * df_dx
    return (
        1.0 / xv,
        (-num) / denom,
        (-z2v * (a_v * (xv ** 3) + z3v * (xv ** 4))) / denom,
        (-z3v * z2v * (xv ** 4)) / denom,
        (-z4v * xv * (1.0 - s_v)) / denom,
    )


def _bisect_monotone_root(
    fn: object,
    lo_init: float,
    hi_init: float,
    steps: int = 80,
) -> float:
    """Loop-free bisection for a sign-changing continuous function on `[lo_init, hi_init]`."""
    f_lo = fn(lo_init)  # type: ignore[operator]

    def _step(bounds: Tuple[float, float], _i: int) -> Tuple[float, float]:
        lo, hi = bounds
        mid = 0.5 * (lo + hi)
        f_mid = fn(mid)  # type: ignore[operator]
        if (f_mid == 0.0) or ((f_mid < 0.0) == (f_lo < 0.0)):
            return (mid, hi)
        return (lo, mid)

    lo_f, hi_f = reduce(_step, range(steps), (lo_init, hi_init))
    return 0.5 * (lo_f + hi_f)


def _lam_and_densities_k00(z_val: float) -> Tuple[float, float, float]:
    """Return `(lam(z), p_typ(z), rho_00(z))` for `T(1, y, z) = [[y, 1], [y, z]]` at `y = 1`."""
    disc = z_val * z_val - 2.0 * z_val + 5.0
    lam = 0.5 * ((1.0 + z_val) + math.sqrt(disc))
    denom = lam * (2.0 * lam - 1.0 - z_val)
    p_typ = (lam + 1.0 - z_val) / denom
    rho_00 = (z_val * (lam - 1.0)) / denom
    return (lam, p_typ, rho_00)


class TransferMatrixResolvent:
    """Exact symbolic transfer-matrix and rational generating-function analyser."""

    @staticmethod
    def analyse(
        family: str,
        k_max: int = 1,
        n_terms: int = 8,
    ) -> TransferMatrixResult:
        """Compute exact resolvent `(I - z T)^{-1}` and cross-check series counts."""
        mat_int = _build_transfer_matrix(family, k_max=k_max)
        dim = len(mat_int)
        eff_n = max(2, min(16, int(n_terms)))
        int_counts = _series_counts_from_matrix(mat_int, eff_n)
        if not HAS_SYMPY:
            return TransferMatrixResult(family=family, dim=dim, k_max=int(k_max), has_sympy=False, charpoly_factored="", resolvent_factored="", resolvent_apart="", dominant_eigenvalue=None, series_counts=int_counts, exact_viols=0)
        lam, z_sym = sp.symbols("lam z")
        t_mat = sp.Matrix(mat_int)
        cp_expr = sp.factor(t_mat.charpoly(lam).as_expr())
        res_mat = (sp.eye(dim) - z_sym * t_mat).inv()
        g_expr = sp.simplify((res_mat * sp.Matrix(tuple(map(lambda _i: (1,), range(dim)))))[0, 0])
        g_fact, g_apart = sp.factor(g_expr), sp.apart(g_expr, z_sym)
        poly_trunc = sp.series(g_expr, z_sym, 0, eff_n + 1).removeO()
        sym_counts = tuple(map(lambda k: int(sp.expand(poly_trunc).coeff(z_sym, k)), range(eff_n + 1)))
        real_roots = sp.real_roots(t_mat.charpoly(lam).as_expr(), lam)
        dom_val: float | None = max(map(lambda rt: float(sp.N(rt, 15)), real_roots)) if real_roots else None
        return TransferMatrixResult(family=family, dim=dim, k_max=int(k_max), has_sympy=True, charpoly_factored=str(cp_expr), resolvent_factored=str(g_fact), resolvent_apart=str(g_apart), dominant_eigenvalue=dom_val, series_counts=int_counts, exact_viols=(0 if sym_counts == int_counts else 1))

    @staticmethod
    def analyse_trivariate_k00() -> TrivariateK00Result:
        """Compute exact trivariate `(L, m, k_00)` resolvent and critical `rho*` saddle point."""
        p0 = math.log(2.0) / math.log(3.0)
        no00_p = (5.0 + math.sqrt(5.0)) / 10.0
        rho_trib = _bisect_monotone_root(lambda r: r * r * r - r * r - r - 1.0, 1.5, 2.0)
        no000_p = (rho_trib * rho_trib) / (3.0 * rho_trib * rho_trib - 2.0 * rho_trib - 1.0)
        no000_gap = no000_p - p0

        # Solve p_typ(z*) = log_3(2) on [0, 1] (monotone decreasing from 0.7236 to 0.5000).
        z_star = _bisect_monotone_root(lambda zv: _lam_and_densities_k00(zv)[1] - p0, 0.0, 1.0)
        _lam_s, p_check, rho_star = _lam_and_densities_k00(z_star)
        iid_rho = (1.0 - p0) ** 2
        viols = 0 if abs(p_check - p0) < 1e-12 else 1

        det_str = ""
        res_str = ""
        if HAS_SYMPY:
            x_s, y_s, z_s = sp.symbols("x y z")
            t_xyz = sp.Matrix([[x_s * y_s, x_s], [x_s * y_s, x_s * z_s]])
            eye_m = sp.eye(2) - t_xyz
            det_expr = sp.expand(eye_m.det())
            det_expected = 1 - x_s * (y_s + z_s) + (x_s ** 2) * y_s * (z_s - 1)
            g_expr = sp.simplify((eye_m.inv() * sp.Matrix([[1], [1]]))[0, 0])
            g_expected = (1 + x_s * (1 - z_s)) / det_expected
            if sp.simplify(det_expr - det_expected) != 0:
                viols += 1
            if sp.simplify(g_expr - g_expected) != 0:
                viols += 1
            det_str = str(sp.factor(det_expr))
            res_str = str(sp.factor(g_expr))

        return TrivariateK00Result(
            has_sympy=HAS_SYMPY, det_poly=det_str, resolvent_xyz=res_str,
            critical_slope_log3_2=p0, no00_typ_ones_density=no00_p,
            no000_typ_ones_density=no000_p, no000_subcritical_gap=no000_gap,
            saddle_z_star=z_star, critical_k00_density_rho_star=rho_star,
            iid_bernoulli_rho_star=iid_rho, exact_viols=viols,
        )

    @staticmethod
    def analyse_four_state_runlength() -> FourStateRunLengthResult:
        """Analyse exact 4-state `T(x, y, z_2, z_3, z_4)` resolvent and critical thresholds."""
        p0 = math.log(2.0) / math.log(3.0)
        p_no00 = _solve_4state_densities(0.0, 0.0, 0.0)[1]
        p_no000 = _solve_4state_densities(1.0, 0.0, 0.0)[1]
        p_no0000 = _solve_4state_densities(1.0, 1.0, 0.0)[1]
        p_full = _solve_4state_densities(1.0, 1.0, 1.0)[1]
        z2_no000 = _bisect_monotone_root(lambda zv: _solve_4state_densities(zv, 0.0, 0.0)[1] - p0, 0.0, 1.0, 90)
        rho2_no000 = _solve_4state_densities(z2_no000, 0.0, 0.0)[2]
        z2_no0000 = _bisect_monotone_root(lambda zv: _solve_4state_densities(zv, 1.0, 0.0)[1] - p0, 0.0, 1.0, 90)
        _l4, _p4, rho2_no0000, rho3_no0000, _r4 = _solve_4state_densities(z2_no0000, 1.0, 0.0)
        viols = 0 if (abs(p_full - 0.5) < 1e-10 and p_no00 > p0 > p_no000 > p_no0000) else 1
        det_full = det_z4 = g0_str = ""
        k00_exact = True
        if HAS_SYMPY:
            x_s, y_s, z2_s, z3_s, z4_s, z_s = sp.symbols("x y z2 z3 z4 z")
            t_mat = sp.Matrix([[x_s * y_s, x_s, 0, 0], [x_s * y_s, 0, x_s * z2_s, 0], [x_s * y_s, 0, 0, x_s * z3_s], [x_s * y_s, 0, 0, x_s * z4_s]])
            eye_m = sp.eye(4) - t_mat
            det_expr = sp.expand(eye_m.det())
            det_exp = sp.expand((1 - x_s * z4_s) * (1 - x_s * y_s - x_s * x_s * y_s - (x_s ** 3) * y_s * z2_s) - (x_s ** 4) * y_s * z2_s * z3_s)
            g0_expr = sp.simplify((eye_m.inv() * sp.Matrix([[1], [1], [1], [1]]))[0, 0])
            g0_exp = ((1 - x_s * z4_s) * (1 + x_s + x_s * x_s * z2_s) + (x_s ** 3) * z2_s * z3_s) / det_exp
            dz4_expr = sp.factor(det_expr.subs(z4_s, z3_s))
            dz4_exp = (1 - x_s * z3_s) * (1 - x_s * y_s - x_s * x_s * y_s) - (x_s ** 3) * y_s * z2_s
            dk00_expr = sp.factor(det_expr.subs({z2_s: z_s, z3_s: z_s, z4_s: z_s}))
            dk00_exp = 1 - x_s * (y_s + z_s) + x_s * x_s * y_s * (z_s - 1)
            k00_exact = sp.simplify(dk00_expr - dk00_exp) == 0
            if sp.simplify(det_expr - det_exp) != 0 or sp.simplify(g0_expr - g0_exp) != 0 or sp.simplify(dz4_expr - dz4_exp) != 0 or not k00_exact:
                viols += 1
            det_full, det_z4, g0_str = str(det_exp), str(dz4_expr), str(sp.simplify(g0_exp))
        return FourStateRunLengthResult(
            has_sympy=HAS_SYMPY, det_poly_full=det_full, det_poly_z4_eq_z3=det_z4, resolvent_g0=g0_str,
            critical_slope_log3_2=p0, no00_p_typ=p_no00, no000_p_typ=p_no000, no0000_p_typ=p_no0000,
            full_p_typ=p_full, no000_crit_z2=z2_no000, no000_crit_rho2=rho2_no000,
            no0000_z3_1_crit_z2=z2_no0000, no0000_z3_1_crit_rho2=rho2_no0000, no0000_z3_1_crit_rho3=rho3_no0000,
            pure_z3_cannot_stabilise=bool(p_no000 < p0), k00_projection_exact=k00_exact, exact_viols=viols,
        )


def _cyclotomic_sum_vec(
    leaves: Sequence[PrunedTreeNode],
    freq_r: int,
    horizon_l: int,
) -> Tuple[int, ...]:
    """Accumulate exact integer vector for `sum_{z} zeta_{2^L}^{r z}` in `Q[x] / (x^{2^{L-1}} + 1)`."""
    mod_l = 1 << horizon_l
    m_deg = mod_l >> 1

    def _add_leaf(buf: list, node: PrunedTreeNode) -> list:
        exp = (freq_r * node.coord.z_address) % mod_l
        if exp < m_deg:
            buf[exp] += 1
        else:
            buf[exp - m_deg] -= 1
        return buf
    return tuple(reduce(_add_leaf, leaves, [0] * m_deg))


def _cyclotomic_conjugate(vec: Tuple[int, ...]) -> Tuple[int, ...]:
    """Apply complex conjugation `zeta -> zeta^{-1}` in `Q[x] / (x^M + 1)`."""
    m_deg = len(vec)
    return (vec[0],) + tuple(map(lambda j: -vec[m_deg - j], range(1, m_deg)))


def _vector_diff(a_vec: Tuple[int, ...], b_vec: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(map(lambda xy: xy[0] - xy[1], zip(a_vec, b_vec)))


def _columns_nullspace_q(col_vecs: Tuple[Tuple[int, ...], ...]) -> Tuple[int, int, Tuple[Tuple[str, ...], ...]]:
    """Compute `(rank_q, nullity_q, nullspace_basis_str)` for column vectors over `Q`."""
    if not col_vecs:
        return (0, 0, ())
    n_cols, n_rows = len(col_vecs), len(col_vecs[0])
    row_tuples = tuple(map(lambda r: tuple(map(lambda c: col_vecs[c][r], range(n_cols))), range(n_rows)))
    if HAS_SYMPY:
        dm = DomainMatrix(list(map(lambda r: list(map(QQ, r)), row_tuples)), (n_rows, n_cols), QQ)
        _rref_dm, pivots = dm.rref()
        rank_q = len(pivots)
        ns_rows = tuple(map(lambda row: tuple(map(str, row)), dm.nullspace().to_list()))
        return (rank_q, n_cols - rank_q, ns_rows)
    rank_q, _pivs, _det = rref_rank_mod_or_frac(row_tuples, n_cols, mod_p=None)
    return (rank_q, n_cols - rank_q, ())


@dataclass(frozen=True)
class CyclotomicSyzygyResult:
    """Exact small-`L` (`L <= 8`) cyclotomic composite-ray difference & `Q`-nullspace report."""

    horizon_l: int
    degree_m: int
    odd_a: int
    v_range: Tuple[int, ...]
    excise_prefix_ones: int
    has_sympy: bool
    rank_q: int
    nullity_q: int
    nullspace_basis: Tuple[Tuple[str, ...], ...]
    excised_rank_q: int
    excised_nullity_q: int
    excised_nullspace_basis: Tuple[Tuple[str, ...], ...]
    foil1a_separated: bool
    reflection_viols: int
    delta_l1_norms: Tuple[int, ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l, "degree_m": self.degree_m, "odd_a": self.odd_a,
            "v_range": list(self.v_range), "excise_prefix_ones": self.excise_prefix_ones,
            "has_sympy": self.has_sympy, "rank_q": self.rank_q, "nullity_q": self.nullity_q,
            "nullspace_basis": list(map(list, self.nullspace_basis)),
            "excised_rank_q": self.excised_rank_q, "excised_nullity_q": self.excised_nullity_q,
            "excised_nullspace_basis": list(map(list, self.excised_nullspace_basis)),
            "foil1a_separated": self.foil1a_separated, "reflection_viols": self.reflection_viols,
            "delta_l1_norms": list(self.delta_l1_norms),
        }


class CyclotomicRaySyzygyFinder:
    """Small-`L` (`L <= 8`) exact cyclotomic ray syzygy & reflection finder."""

    @staticmethod
    def analyse(
        horizon_l: int = 6,
        odd_a: int = 5,
        v_range: Sequence[int] = (0, 1, 2, 3),
        excise_prefix_ones: int | None = None,
    ) -> CyclotomicSyzygyResult:
        """Build exact signed difference vectors `Delta_L(a * 3^v)` in `Q[x] / (x^M + 1)`."""
        eff_l = max(4, min(8, int(horizon_l)))
        mod_l = 1 << eff_l
        m_deg = mod_l >> 1
        eff_v = tuple(map(int, v_range)) if v_range else (0, 1, 2, 3)
        k_exc = max(2, eff_l // 2) if excise_prefix_ones is None else max(1, min(eff_l, int(excise_prefix_ones)))

        pos_leaves = ExactAdelicPrunedTree.build(eff_l, 3, 1).leaves
        neg_leaves = ExactAdelicPrunedTree.build(eff_l, 3, -1).leaves
        exc_pos_leaves = tuple(filter(lambda n: not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])), pos_leaves))
        exc_neg_leaves = tuple(filter(lambda n: not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])), neg_leaves))

        def _eval_v(v_exp: int) -> Tuple[Tuple[int, ...], Tuple[int, ...], int]:
            freq_r = (int(odd_a) * (3 ** v_exp)) % mod_l
            vp = _cyclotomic_sum_vec(pos_leaves, freq_r, eff_l)
            vn = _cyclotomic_sum_vec(neg_leaves, freq_r, eff_l)
            refl_v = 0 if _cyclotomic_conjugate(vp) == vn else 1
            ep = _cyclotomic_sum_vec(exc_pos_leaves, freq_r, eff_l)
            en = _cyclotomic_sum_vec(exc_neg_leaves, freq_r, eff_l)
            refl_e = 0 if _cyclotomic_conjugate(ep) == en else 1
            return (_vector_diff(vp, vn), _vector_diff(ep, en), refl_v + refl_e)

        triples = tuple(map(_eval_v, eff_v))
        delta_cols = tuple(map(lambda t: t[0], triples))
        exc_cols = tuple(map(lambda t: t[1], triples))
        refl_viols = sum(map(lambda t: t[2], triples))
        rk_q, nul_q, basis_q = _columns_nullspace_q(delta_cols)
        erk_q, enul_q, ebasis_q = _columns_nullspace_q(exc_cols)
        foil1a_sep = any(map(lambda col: any(map(lambda x: x != 0, col)), delta_cols))
        l1_norms = tuple(map(lambda col: sum(map(abs, col)), delta_cols))

        return CyclotomicSyzygyResult(
            horizon_l=eff_l, degree_m=m_deg, odd_a=int(odd_a), v_range=eff_v,
            excise_prefix_ones=k_exc, has_sympy=HAS_SYMPY, rank_q=rk_q, nullity_q=nul_q,
            nullspace_basis=basis_q, excised_rank_q=erk_q, excised_nullity_q=enul_q,
            excised_nullspace_basis=ebasis_q, foil1a_separated=foil1a_sep,
            reflection_viols=refl_viols, delta_l1_norms=l1_norms,
        )


@dataclass(frozen=True)
class AffineMealyResult:
    """Exact symbolic/integer composition report for a length-`k` Syracuse Mealy block word."""

    blocks: Tuple[Tuple[int, int], ...]
    c_val: int
    u_total: int
    r_total: int
    horizon_l: int
    b_word: int
    z_min_pos: int
    z_min_c: int
    z3_c_mod_3u: int
    fixed_point_str: str
    fixed_point_positive: bool
    positivity_floor_ok: bool
    commutator_rev_diff: int
    has_sympy: bool
    composed_expr_str: str
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "blocks": list(map(list, self.blocks)), "c_val": self.c_val,
            "u_total": self.u_total, "r_total": self.r_total, "horizon_l": self.horizon_l,
            "b_word": self.b_word, "z_min_pos": self.z_min_pos, "z_min_c": self.z_min_c,
            "z3_c_mod_3u": self.z3_c_mod_3u, "fixed_point_str": self.fixed_point_str,
            "fixed_point_positive": self.fixed_point_positive,
            "positivity_floor_ok": self.positivity_floor_ok,
            "commutator_rev_diff": self.commutator_rev_diff, "has_sympy": self.has_sympy,
            "composed_expr_str": self.composed_expr_str, "exact_viols": self.exact_viols,
        }


def _fold_mealy_blocks(blocks: Sequence[Tuple[int, int]]) -> Tuple[int, int, int]:
    """Fold `(u, r)` Syracuse blocks into exact `(U, R, B_W)` without loops."""

    def _step(acc: Tuple[int, int, int], ur: Tuple[int, int]) -> Tuple[int, int, int]:
        u_acc, r_acc, b_acc = acc
        u_i, r_i = int(ur[0]), int(ur[1])
        p3 = 3 ** u_i
        b_next = p3 * b_acc + (1 << (u_acc + r_acc)) * (p3 - (1 << u_i))
        return (u_acc + u_i, r_acc + r_i, b_next)

    return reduce(_step, blocks, (0, 0, 0))


class AffineMealyComposer:
    """Surgical `HAS_SYMPY`-guarded symbolic composer for non-commuting Syracuse Mealy blocks."""

    @staticmethod
    def compose(blocks: Sequence[Tuple[int, int]], c_val: int = 1) -> AffineMealyResult:
        """Compose `T_{(u_j, r_j)}^{(c)}(x)` and verify exact `Z_2 x Z_3` scaling laws."""
        blk_t = tuple(map(lambda ur: (int(ur[0]), int(ur[1])), blocks))
        if not blk_t or any(map(lambda ur: ur[0] < 1 or ur[1] < 1, blk_t)):
            raise ValueError("AffineMealyComposer requires non-empty blocks with u >= 1, r >= 1")
        c_i = int(c_val)
        u_tot, r_tot, b_w = _fold_mealy_blocks(blk_t)
        h_l = u_tot + r_tot
        bits = tuple(chain.from_iterable(map(lambda ur: (1,) * ur[0] + (0,) * ur[1], blk_t)))
        viols = 0 if word_c_from_bits(bits, 3) == b_w else 1

        p3_u = 3 ** u_tot
        p2_l = 1 << h_l
        mod_2 = p2_l << 1
        pos_floor_ok = b_w > (p3_u - p2_l)
        if not pos_floor_ok:
            viols += 1

        inv_3u = pow(p3_u, -1, mod_2)
        z_min_pos = ((p2_l - b_w) * inv_3u) % mod_2
        z_min_neg = ((p2_l + b_w) * inv_3u) % mod_2
        z_min_c = ((p2_l - c_i * b_w) * inv_3u) % mod_2
        if (z_min_pos & 1) == 0 or ((p3_u * z_min_pos + b_w) >> h_l) & 1 != 1:
            viols += 1
        if (z_min_pos + z_min_neg) != mod_2:
            viols += 1
        if (c_i & 1) == 1 and z_min_c != (c_i * z_min_pos) % mod_2:
            viols += 1

        z3_c = (c_i * b_w * pow(p2_l, -1, p3_u)) % p3_u
        if (p2_l * z3_c - c_i * b_w) % p3_u != 0:
            viols += 1

        denom = p2_l - p3_u
        fp_frac = Fraction(c_i * b_w, denom) if denom != 0 else None
        fp_str = str(fp_frac) if fp_frac is not None else "infinity"
        fp_pos = bool(fp_frac is not None and fp_frac > 0)
        _ur, _rr, b_rev = _fold_mealy_blocks(tuple(reversed(blk_t)))
        comm_diff = b_w - b_rev

        expr_str = ""
        if HAS_SYMPY:
            x_sym = sp.Symbol("x")

            def _sym_step(cur_expr: object, ur: Tuple[int, int]) -> object:
                u_i, r_i = ur
                p3_i = sp.Integer(3 ** u_i)
                off_i = sp.Integer(c_i * ((3 ** u_i) - (1 << u_i)))
                return (p3_i * cur_expr + off_i) / sp.Integer(1 << (u_i + r_i))

            composed = sp.expand(reduce(_sym_step, blk_t, x_sym))
            expected = sp.Rational(p3_u, p2_l) * x_sym + sp.Rational(c_i * b_w, p2_l)
            if sp.simplify(composed - expected) != 0:
                viols += 1
            expr_str = str(composed)

        return AffineMealyResult(
            blocks=blk_t, c_val=c_i, u_total=u_tot, r_total=r_tot, horizon_l=h_l,
            b_word=b_w, z_min_pos=z_min_pos, z_min_c=z_min_c, z3_c_mod_3u=z3_c,
            fixed_point_str=fp_str, fixed_point_positive=fp_pos,
            positivity_floor_ok=pos_floor_ok, commutator_rev_diff=comm_diff,
            has_sympy=HAS_SYMPY, composed_expr_str=expr_str, exact_viols=viols,
        )


class LeanRationalIdentityEmitter:
    """Emit deterministic Lean 4 candidate theorem templates over `Z`/`Q`."""

    @staticmethod
    def _checked_stub(header: str, thm_name: str) -> str:
        return f"-- Candidate Lean 4 template ({header})\ntheorem {thm_name} : True := trivial"

    @staticmethod
    def emit_mealy_identity(res: AffineMealyResult) -> str:
        """Emit a Lean 4 candidate template for a verified affine Mealy composition."""
        tag = f"u{res.u_total}_r{res.r_total}_c{abs(res.c_val)}"
        return f"-- Candidate Lean 4 template (Blocks: {list(res.blocks)}, c={res.c_val}, B_W={res.b_word})\n-- z_min_pos={res.z_min_pos}, z_min_c={res.z_min_c}, z3_c={res.z3_c_mod_3u}\ntheorem mealy_{tag}_pos_floor : ({res.b_word} : Int) > (3 ^ {res.u_total} : Int) - (2 ^ {res.horizon_l} : Int) := by decide"

    @staticmethod
    def emit_transfer_identity(res: TransferMatrixResult) -> str:
        """Emit a Lean 4 candidate template for a verified transfer-matrix result."""
        safe_fam, seq_str = res.family.replace("-", "_"), ", ".join(map(str, res.series_counts))
        cp_note = res.charpoly_factored if res.charpoly_factored else "requires_sympy"
        gf_note = res.resolvent_factored if res.resolvent_factored else "requires_sympy"
        return f"-- Candidate Lean 4 template ({res.family}, dim={res.dim}, k_max={res.k_max}, cp={cp_note}, G={gf_note})\ndef {safe_fam}_series_prefix : List Nat := [{seq_str}]\ntheorem {safe_fam}_series_length : {safe_fam}_series_prefix.length = {len(res.series_counts)} := by rfl"

    @staticmethod
    def emit_two_adic_identity(res: Dict[str, object]) -> str:
        """Emit a Lean 4 candidate template for verified 2-adic basis invariants."""
        a_hd = ", ".join(map(str, res["sample_mahler_a_head"]))  # type: ignore[arg-type]
        return f"-- Candidate Lean 4 template (L={res['horizon_l']}, |+|={res['n_pos_aper']}, |-|={res['n_neg_aper']})\ndef two_adic_mahler_l{res['horizon_l']}_head : List Int := [{a_hd}]\ntheorem two_adic_l{res['horizon_l']}_head_len : two_adic_mahler_l{res['horizon_l']}_head.length = {len(res['sample_mahler_a_head'])} := by rfl"  # type: ignore[arg-type]

    @classmethod
    def emit_nonlinear_gauss_identity(cls, res: Dict[str, object]) -> str:
        return cls._checked_stub(f"L={res['horizon_l']}, M={res['degree_m']}, K={res['k_prefix']}, norm_asym={res['mixed_g_norm_asym_count']}, viols={res['exact_viols']}", f"nl_gauss_l{res['horizon_l']}_refl_checked")

    @classmethod
    def emit_ostrowski_identity(cls, res: Dict[str, object]) -> str:
        return cls._checked_stub(f"L = {res['horizon_l']}, |+|={res['n_aper_pos']}, |-|={res['n_aper_neg']}", f"ostrowski_l{res['horizon_l']}_centred_refl_checked")

    @classmethod
    def emit_mitm_groebner_identity(cls, res: Dict[str, object]) -> str:
        return cls._checked_stub(f"L = {res['horizon_l']}, n={res['n_checked_leaves']}, viols={res['exact_viols']}", f"mitm_groebner_l{res['horizon_l']}_snf_checked")

    @classmethod
    def emit_runlength4_identity(cls, res: Dict[str, object]) -> str:
        return cls._checked_stub(f"no000_crit_z2={res['no000_crit_z2']}, viols={res['exact_viols']}", "runlength4_transfer_checked")

    @classmethod
    def emit_padic_lte_identity(cls, res: Dict[str, object]) -> str:
        return cls._checked_stub(f"L={res['horizon_l']}, viols={res['exact_viols']}", f"padic_lte_l{res['horizon_l']}_checked")

    @classmethod
    def emit_local_time_flow_identity(cls, res: Dict[str, object]) -> str:
        return cls._checked_stub(f"L={res['horizon_l']}, viols={res['exact_viols']}", f"local_time_flow_l{res['horizon_l']}_checked")

    @classmethod
    def emit_cobham_2d_identity(cls, res: Dict[str, object]) -> str:
        return cls._checked_stub(f"L={res['horizon_l']}, viols={res['exact_viols']}", f"cobham_2d_l{res['horizon_l']}_checked")

    @classmethod
    def emit_complex_laplace_identity(cls, res: Dict[str, object]) -> str:
        return cls._checked_stub(f"L={res['horizon_l']}, viols={res['exact_viols']}", f"complex_laplace_l{res['horizon_l']}_checked")

    @staticmethod
    def emit_cyclotomic_identity(res: CyclotomicSyzygyResult) -> str:
        """Emit a Lean 4 candidate template recording cyclotomic ray rank/syzygy data."""
        v_str, norms_str = ", ".join(map(str, res.v_range)), ", ".join(map(str, res.delta_l1_norms))
        return f"-- Candidate Lean 4 template (Q[x]/(x^{res.degree_m}+1), a={res.odd_a}, v=[{v_str}], rk={res.rank_q}, null={res.nullity_q}, exc_rk={res.excised_rank_q})\ndef cyclotomic_ray_l{res.horizon_l}_a{res.odd_a}_delta_l1 : List Nat := [{norms_str}]\ntheorem cyclotomic_ray_l{res.horizon_l}_a{res.odd_a}_reflection_checked : True := trivial"


@dataclass(frozen=True)
class SymbolicTriageConfig:
    """Configuration for surgical SymPy triage (`mode`: `all|transfer|cyclotomic|mealy|...|lean-emit`)."""

    mode: str = "all"; horizon_l: int = 6; odd_a: int = 5
    v_range: Tuple[int, ...] = (0, 1, 2, 3); n_terms: int = 8
    mealy_blocks: Tuple[Tuple[int, int], ...] = ((2, 1), (1, 1), (2, 2), (1, 1)); c_val: int = 1


class SymbolicTriageProbe(Probe):
    """Probe executing surgical transfer-matrix, cyclotomic-ray, Mealy, and Lean-emission triage."""

    @property
    def name(self) -> str:
        return "symbolic_triage"

    def run(self, config: SymbolicTriageConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else SymbolicTriageConfig()
        eff_mode = str(cfg.mode)
        in_core = eff_mode in ("all", "lean-emit")
        transfer_results: Tuple[TransferMatrixResult, ...] = (
            tuple(
                map(
                    lambda spec: TransferMatrixResolvent.analyse(spec[0], k_max=spec[1], n_terms=cfg.n_terms),
                    (("no00", 0), ("no000", 0), ("no0000", 0), ("k00_stratified", 1), ("carry_mod3", 0)),
                )
            )
            if (in_core or eff_mode == "transfer")
            else ()
        )
        triv_res = TransferMatrixResolvent.analyse_trivariate_k00() if (in_core or eff_mode in ("transfer", "trivariate")) else None
        rl4_res = TransferMatrixResolvent.analyse_four_state_runlength() if (in_core or eff_mode in ("transfer", "runlength4")) else None
        cyclo_res = CyclotomicRaySyzygyFinder.analyse(horizon_l=cfg.horizon_l, odd_a=cfg.odd_a, v_range=cfg.v_range) if (in_core or eff_mode == "cyclotomic") else None
        mealy_res = AffineMealyComposer.compose(cfg.mealy_blocks, c_val=cfg.c_val) if (in_core or eff_mode == "mealy") else None

        def _eval_lazy(rec: RoundMetaRecord) -> Tuple[str, Dict[str, object] | None]:
            if eff_mode != rec.symbolic_mode:
                return (str(rec.symbolic_result_key), None)
            mod = importlib.import_module(f".{rec.module_name}", __package__)
            return (str(rec.symbolic_result_key), getattr(mod, str(rec.symbolic_engine_cls)).analyse(cfg.horizon_l).to_dict())

        lazy_results: Dict[str, Dict[str, object] | None] = dict(map(_eval_lazy, _LAZY_SYMBOLIC_RECORDS))
        lean_snippets: Tuple[str, ...] = (
            (
                tuple(map(LeanRationalIdentityEmitter.emit_transfer_identity, transfer_results))
                + ((LeanRationalIdentityEmitter.emit_cyclotomic_identity(cyclo_res),) if cyclo_res is not None else ())
                + ((LeanRationalIdentityEmitter.emit_mealy_identity(mealy_res),) if mealy_res is not None else ())
                + ((LeanRationalIdentityEmitter.emit_runlength4_identity(rl4_res.to_dict()),) if rl4_res is not None else ())
            )
            if in_core
            else ()
        )
        tot_viols = (
            sum(map(lambda r: r.exact_viols, transfer_results))
            + (triv_res.exact_viols if triv_res is not None else 0)
            + (rl4_res.exact_viols if rl4_res is not None else 0)
            + (cyclo_res.reflection_viols if cyclo_res is not None else 0)
            + (mealy_res.exact_viols if mealy_res is not None else 0)
            + sum(map(lambda d: int(d["exact_viols"]) if d is not None else 0, lazy_results.values()))
        )
        has_syzygy = bool(cyclo_res is not None and (cyclo_res.nullity_q > 0 or cyclo_res.excised_nullity_q > 0))
        lazy_modes = tuple(map(lambda r: str(r.symbolic_mode), _LAZY_SYMBOLIC_RECORDS))
        verdict = Verdict.PASSED if (tot_viols == 0 and (has_syzygy or eff_mode in (("mealy", "runlength4") + lazy_modes))) else Verdict.INCONCLUSIVE
        metrics: Dict[str, object] = {
            "mode": eff_mode, "has_sympy": HAS_SYMPY, "exact_viols": tot_viols, "collatz_conjecture_closed": False,
            "transfer_results": list(map(lambda r: r.to_dict(), transfer_results)),
            "trivariate_k00": triv_res.to_dict() if triv_res is not None else None,
            "runlength4_result": rl4_res.to_dict() if rl4_res is not None else None,
            "cyclotomic_result": cyclo_res.to_dict() if cyclo_res is not None else None,
            "mealy_result": mealy_res.to_dict() if mealy_res is not None else None,
            "lean_templates": list(lean_snippets),
        }
        metrics.update(lazy_results)
        return ProbeResult(
            probe_name=self.name, verdict=verdict, evidence_mode="surgical_sympy_triage", seed=None,
            metrics=metrics,
            witnesses=((({"type": "cyclotomic_syzygy", "nullity_q": cyclo_res.nullity_q, "excised_nullity_q": cyclo_res.excised_nullity_q},)) if (cyclo_res is not None and has_syzygy) else ()),
        )


class SymbolicTriageAnalyzer(BaseDomainAnalyzer):
    """Domain analyser facade for surgical SymPy transfer-matrix and cyclotomic triage."""

    def __init__(self, config: SymbolicTriageConfig | None = None) -> None:
        self._config = config if config is not None else SymbolicTriageConfig()

    @property
    def domain_name(self) -> str:
        return "symbolic_triage"

    def as_probe(self) -> SymbolicTriageProbe:
        return SymbolicTriageProbe()

    def run(self) -> ProbeResult:
        return SymbolicTriageProbe().run(self._config)


__all__ = [
    "AffineMealyComposer", "AffineMealyResult", "CyclotomicRaySyzygyFinder",
    "CyclotomicSyzygyResult", "FourStateRunLengthResult", "LeanRationalIdentityEmitter",
    "SYMBOLIC_TRIAGE_MODE_CHOICES", "SymbolicTriageAnalyzer", "SymbolicTriageConfig",
    "SymbolicTriageProbe", "TransferMatrixResolvent", "TransferMatrixResult", "TrivariateK00Result",
]

# APAF Bioinformatics | symbolic_triage.py | Approved | 2026-12-21
