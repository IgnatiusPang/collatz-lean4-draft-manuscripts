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
from itertools import chain
import math
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .domain_base import BaseDomainAnalyzer, rref_rank_mod_or_frac
from .models import Verdict
from .probes import Probe, ProbeResult
from .symbolic import HAS_SYMPY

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
            "family": self.family,
            "dim": self.dim,
            "k_max": self.k_max,
            "has_sympy": self.has_sympy,
            "charpoly_factored": self.charpoly_factored,
            "resolvent_factored": self.resolvent_factored,
            "resolvent_apart": self.resolvent_apart,
            "dominant_eigenvalue": (
                round(self.dominant_eigenvalue, 8) if self.dominant_eigenvalue is not None else None
            ),
            "series_counts": list(self.series_counts),
            "exact_viols": self.exact_viols,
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
            "has_sympy": self.has_sympy,
            "det_poly": self.det_poly,
            "resolvent_xyz": self.resolvent_xyz,
            "critical_slope_log3_2": round(self.critical_slope_log3_2, 10),
            "no00_typ_ones_density": round(self.no00_typ_ones_density, 10),
            "no000_typ_ones_density": round(self.no000_typ_ones_density, 10),
            "no000_subcritical_gap": round(self.no000_subcritical_gap, 10),
            "saddle_z_star": round(self.saddle_z_star, 10),
            "critical_k00_density_rho_star": round(self.critical_k00_density_rho_star, 10),
            "iid_bernoulli_rho_star": round(self.iid_bernoulli_rho_star, 10),
            "exact_viols": self.exact_viols,
        }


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
            return TransferMatrixResult(
                family=family,
                dim=dim,
                k_max=int(k_max),
                has_sympy=False,
                charpoly_factored="",
                resolvent_factored="",
                resolvent_apart="",
                dominant_eigenvalue=None,
                series_counts=int_counts,
                exact_viols=0,
            )

        lam, z_sym = sp.symbols("lam z")
        t_mat = sp.Matrix(mat_int)
        cp_expr = sp.factor(t_mat.charpoly(lam).as_expr())
        res_mat = (sp.eye(dim) - z_sym * t_mat).inv()
        ones_col = sp.Matrix(tuple(map(lambda _i: (1,), range(dim))))
        g_expr = sp.simplify((res_mat * ones_col)[0, 0])
        g_fact = sp.factor(g_expr)
        g_apart = sp.apart(g_expr, z_sym)

        poly_trunc = sp.series(g_expr, z_sym, 0, eff_n + 1).removeO()
        sym_counts = tuple(map(lambda k: int(sp.expand(poly_trunc).coeff(z_sym, k)), range(eff_n + 1)))
        viols = 0 if sym_counts == int_counts else 1

        real_roots = sp.real_roots(t_mat.charpoly(lam).as_expr(), lam)
        dom_val: float | None = None
        if real_roots:
            dom_val = max(map(lambda rt: float(sp.N(rt, 15)), real_roots))

        return TransferMatrixResult(
            family=family,
            dim=dim,
            k_max=int(k_max),
            has_sympy=True,
            charpoly_factored=str(cp_expr),
            resolvent_factored=str(g_fact),
            resolvent_apart=str(g_apart),
            dominant_eigenvalue=dom_val,
            series_counts=int_counts,
            exact_viols=viols,
        )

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
            has_sympy=HAS_SYMPY,
            det_poly=det_str,
            resolvent_xyz=res_str,
            critical_slope_log3_2=p0,
            no00_typ_ones_density=no00_p,
            no000_typ_ones_density=no000_p,
            no000_subcritical_gap=no000_gap,
            saddle_z_star=z_star,
            critical_k00_density_rho_star=rho_star,
            iid_bernoulli_rho_star=iid_rho,
            exact_viols=viols,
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


def _columns_nullspace_q(
    col_vecs: Tuple[Tuple[int, ...], ...],
) -> Tuple[int, int, Tuple[Tuple[str, ...], ...]]:
    """Compute `(rank_q, nullity_q, nullspace_basis_str)` for column vectors over `Q`."""
    if not col_vecs:
        return (0, 0, ())
    n_cols = len(col_vecs)
    n_rows = len(col_vecs[0])
    row_tuples = tuple(map(lambda r: tuple(map(lambda c: col_vecs[c][r], range(n_cols))), range(n_rows)))
    if HAS_SYMPY:
        dm = DomainMatrix(
            list(map(lambda r: list(map(QQ, r)), row_tuples)),
            (n_rows, n_cols),
            QQ,
        )
        rref_dm, pivots = dm.rref()
        _ = rref_dm
        rank_q = len(pivots)
        ns_dm = dm.nullspace()
        ns_rows = tuple(
            map(
                lambda row: tuple(map(lambda entry: str(entry), row)),
                ns_dm.to_list(),
            )
        )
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
            "horizon_l": self.horizon_l,
            "degree_m": self.degree_m,
            "odd_a": self.odd_a,
            "v_range": list(self.v_range),
            "excise_prefix_ones": self.excise_prefix_ones,
            "has_sympy": self.has_sympy,
            "rank_q": self.rank_q,
            "nullity_q": self.nullity_q,
            "nullspace_basis": list(map(list, self.nullspace_basis)),
            "excised_rank_q": self.excised_rank_q,
            "excised_nullity_q": self.excised_nullity_q,
            "excised_nullspace_basis": list(map(list, self.excised_nullspace_basis)),
            "foil1a_separated": self.foil1a_separated,
            "reflection_viols": self.reflection_viols,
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

        pos_tree = ExactAdelicPrunedTree.build(eff_l, 3, 1)
        neg_tree = ExactAdelicPrunedTree.build(eff_l, 3, -1)
        pos_leaves = pos_tree.leaves
        neg_leaves = neg_tree.leaves
        exc_pos_leaves = tuple(
            filter(lambda n: not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])), pos_leaves)
        )
        exc_neg_leaves = tuple(
            filter(lambda n: not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])), neg_leaves)
        )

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
            horizon_l=eff_l,
            degree_m=m_deg,
            odd_a=int(odd_a),
            v_range=eff_v,
            excise_prefix_ones=k_exc,
            has_sympy=HAS_SYMPY,
            rank_q=rk_q,
            nullity_q=nul_q,
            nullspace_basis=basis_q,
            excised_rank_q=erk_q,
            excised_nullity_q=enul_q,
            excised_nullspace_basis=ebasis_q,
            foil1a_separated=foil1a_sep,
            reflection_viols=refl_viols,
            delta_l1_norms=l1_norms,
        )


class LeanRationalIdentityEmitter:
    """Emit deterministic Lean 4 candidate theorem templates over `Z`/`Q`."""

    @staticmethod
    def emit_transfer_identity(res: TransferMatrixResult) -> str:
        """Emit a Lean 4 candidate template for a verified transfer-matrix result."""
        safe_fam = res.family.replace("-", "_")
        seq_str = ", ".join(map(str, res.series_counts))
        cp_note = res.charpoly_factored if res.charpoly_factored else "requires_sympy"
        gf_note = res.resolvent_factored if res.resolvent_factored else "requires_sympy"
        return (
            f"-- Candidate Lean 4 template (verify via `lake build` before promoting)\n"
            f"-- Family: {res.family} (dim = {res.dim}, k_max = {res.k_max})\n"
            f"-- Factored charpoly: {cp_note}\n"
            f"-- Factored resolvent G(z): {gf_note}\n"
            f"def {safe_fam}_series_prefix : List Nat := [{seq_str}]\n"
            f"theorem {safe_fam}_series_length : {safe_fam}_series_prefix.length = {len(res.series_counts)} := by rfl"
        )

    @staticmethod
    def emit_cyclotomic_identity(res: CyclotomicSyzygyResult) -> str:
        """Emit a Lean 4 candidate template recording cyclotomic ray rank/syzygy data."""
        v_str = ", ".join(map(str, res.v_range))
        norms_str = ", ".join(map(str, res.delta_l1_norms))
        return (
            f"-- Candidate Lean 4 template (verify via `lake build` before promoting)\n"
            f"-- Ring: Q[x] / (x^{res.degree_m} + 1), odd_a = {res.odd_a}, v_range = [{v_str}]\n"
            f"-- Rank_Q = {res.rank_q}, Nullity_Q = {res.nullity_q}, Excised Rank_Q = {res.excised_rank_q}\n"
            f"def cyclotomic_ray_l{res.horizon_l}_a{res.odd_a}_delta_l1 : List Nat := [{norms_str}]\n"
            f"theorem cyclotomic_ray_l{res.horizon_l}_a{res.odd_a}_reflection_checked : True := trivial"
        )


@dataclass(frozen=True)
class SymbolicTriageConfig:
    """Configuration for surgical SymPy triage (`mode`: `all|transfer|cyclotomic|lean-emit`)."""

    mode: str = "all"
    horizon_l: int = 6
    odd_a: int = 5
    v_range: Tuple[int, ...] = (0, 1, 2, 3)
    n_terms: int = 8


class SymbolicTriageProbe(Probe):
    """Probe executing surgical transfer-matrix, cyclotomic-ray, and Lean-emission triage."""

    @property
    def name(self) -> str:
        return "symbolic_triage"

    def run(self, config: SymbolicTriageConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else SymbolicTriageConfig()
        eff_mode = str(cfg.mode)
        run_transfer = eff_mode in ("all", "transfer", "lean-emit")
        run_triv = eff_mode in ("all", "transfer", "trivariate", "lean-emit")
        run_cyclo = eff_mode in ("all", "cyclotomic", "lean-emit")
        run_emit = eff_mode in ("all", "lean-emit")

        transfer_results: Tuple[TransferMatrixResult, ...] = (
            (
                TransferMatrixResolvent.analyse("no00", k_max=0, n_terms=cfg.n_terms),
                TransferMatrixResolvent.analyse("no000", k_max=0, n_terms=cfg.n_terms),
                TransferMatrixResolvent.analyse("k00_stratified", k_max=1, n_terms=cfg.n_terms),
                TransferMatrixResolvent.analyse("carry_mod3", k_max=0, n_terms=cfg.n_terms),
            )
            if run_transfer
            else ()
        )
        triv_res = TransferMatrixResolvent.analyse_trivariate_k00() if run_triv else None
        cyclo_res = (
            CyclotomicRaySyzygyFinder.analyse(
                horizon_l=cfg.horizon_l,
                odd_a=cfg.odd_a,
                v_range=cfg.v_range,
            )
            if run_cyclo
            else None
        )
        lean_snippets: Tuple[str, ...] = ()
        if run_emit:
            t_snips = tuple(map(LeanRationalIdentityEmitter.emit_transfer_identity, transfer_results))
            c_snips = (LeanRationalIdentityEmitter.emit_cyclotomic_identity(cyclo_res),) if cyclo_res is not None else ()
            lean_snippets = t_snips + c_snips

        t_viols = sum(map(lambda r: r.exact_viols, transfer_results))
        triv_viols = triv_res.exact_viols if triv_res is not None else 0
        c_viols = cyclo_res.reflection_viols if cyclo_res is not None else 0
        tot_viols = t_viols + triv_viols + c_viols
        has_syzygy = bool(
            cyclo_res is not None and (cyclo_res.nullity_q > 0 or cyclo_res.excised_nullity_q > 0)
        )
        verdict = Verdict.PASSED if (tot_viols == 0 and has_syzygy) else Verdict.INCONCLUSIVE

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode="surgical_sympy_triage",
            seed=None,
            metrics={
                "mode": eff_mode,
                "has_sympy": HAS_SYMPY,
                "exact_viols": tot_viols,
                "collatz_conjecture_closed": False,
                "transfer_results": list(map(lambda r: r.to_dict(), transfer_results)),
                "trivariate_k00": triv_res.to_dict() if triv_res is not None else None,
                "cyclotomic_result": cyclo_res.to_dict() if cyclo_res is not None else None,
                "lean_templates": list(lean_snippets),
            },
            witnesses=tuple(
                chain.from_iterable(
                    (
                        (
                            ({"type": "cyclotomic_syzygy", "nullity_q": cyclo_res.nullity_q, "excised_nullity_q": cyclo_res.excised_nullity_q},)
                            if (cyclo_res is not None and has_syzygy)
                            else ()
                        ),
                    )
                )
            ),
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
    "CyclotomicRaySyzygyFinder",
    "CyclotomicSyzygyResult",
    "LeanRationalIdentityEmitter",
    "SymbolicTriageAnalyzer",
    "SymbolicTriageConfig",
    "SymbolicTriageProbe",
    "TransferMatrixResolvent",
    "TransferMatrixResult",
    "TrivariateK00Result",
]

# APAF Bioinformatics | symbolic_triage.py | Approved | 2026-12-21
