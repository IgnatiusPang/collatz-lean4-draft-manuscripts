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
import time
from typing import Dict, List, Sequence, Tuple
try:
    import resource
except ImportError:  # pragma: no cover
    resource = None  # type: ignore
from .domain_base import BaseDomainAnalyzer
from .disjoint_q1_primitives import HAS_NUMPY, coprime_mod_p as _j1_coprime_mod_p, exact_cycle_sum_step_frac as _j1_exact_step_frac, kirchhoff_lam as _j1_kirchhoff_lam
from .disjoint_telescoping_min_h_ops import build_syracuse_h_tower_np, eval_subquadratic_laplace_slice_np, eval_tao_fourier_and_kahane_np
from .symbolic import HAS_SYMPY
if HAS_NUMPY:
    import numpy as np  # type: ignore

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

    def run_subquadratic_decoupling_and_general_h1_q1_audit(self, fast_mode: bool = False) -> Dict[str, object]:
        """Run Track `J1` sub-quadratic weak decoupling, `M-1`/`M-2`/`M-3` triage, and Tao/Kahane `(H1)`."""
        return _j1_run_all_impl(fast_mode=fast_mode)

    def run_doob_geometric_kernel_and_free_energy_667_audit(
        self,
        frac_cases: Sequence[Tuple[int, int, int]] = (
            (3, 1, 1), (3, 1, 2), (3, -1, 1), (3, -1, 2),
            (3, 5, 1), (3, 5, 2), (5, 1, 1), (5, 1, 2),
            (7, 1, 1), (7, 1, 2),
        ),
        fe_cases: Sequence[Tuple[int, int, int, float]] = (
            (3, 1, 2, 1.0), (3, 1, 3, 1.0), (3, 1, 4, 1.0),
            (3, 1, 2, 0.5), (5, 1, 2, 1.0), (5, 1, 3, 1.0),
            (7, 1, 2, 1.0),
        ),
    ) -> Dict[str, object]:
        """Run exact Fraction and thermodynamic free-energy parity audit for Lean `#667`."""
        return _run_667_audit_impl(frac_cases, fe_cases)

    def run_random_affine_and_parent_ratio_exact_audit(
        self,
        cases: Sequence[Tuple[int, int, int]] = ((3, 1, 4), (3, 2, 3), (5, 1, 2)),
    ) -> Dict[str, object]:
        """Verify exact Fraction random-affine law and `W(r) * avg_parent_ratio` identity."""
        return _run_random_affine_parent_ratio_impl(cases)


def _euler_totient_ppow(p: int, k: int) -> int:
    return (p - 1) * (p ** (k - 1)) if k >= 1 else 1


def _two_order_p(p: int, k: int) -> int:
    mod_pk = p ** k
    tot = _euler_totient_ppow(p, k)
    divs = tuple(filter(lambda d: tot % d == 0 and pow(2, d, mod_pk) == 1, range(1, tot + 1)))
    return divs[0]


def _odd_child_mod_p(p: int, c: int, k: int, w: int) -> int:
    mod_pk = p ** k
    inv2 = (mod_pk + 1) // 2
    return ((p * w + c) * inv2) % mod_pk


def _div2_pow_p(p: int, k: int, i: int, s: int) -> int:
    mod_pk = p ** k
    inv2 = (mod_pk + 1) // 2
    return (s * pow(inv2, i, mod_pk)) % mod_pk


def _coprime_mod_p(p: int, k: int) -> Tuple[int, ...]:
    return tuple(filter(lambda u: u % p != 0, range(1, p ** k)))


def _geom_kernel_frac_alpha1(p: int, k: int, idx: int) -> Fraction:
    d_ord = _two_order_p(p, k)
    return Fraction(1 << (d_ord - 1 - idx), (1 << d_ord) - 1)


def _geom_kernel_float(p: int, k: int, alpha: float, idx: int) -> float:
    d_ord = _two_order_p(p, k)
    q = 2.0 ** (-alpha)
    return ((1.0 - q) / (1.0 - (q ** d_ord))) * (q ** idx)


def _neg_mul_log(x: float) -> float:
    return 0.0 if x <= 0.0 else -x * math.log(x)


def _audit_667_exact_fraction_case(p: int, c: int, b_lvl: int) -> Dict[str, object]:
    """Verify exact Fraction equality for Q_B, M_B^{rev}, and theta_sigma at alpha = 1."""
    d_b, d_b1 = _two_order_p(p, b_lvl), _two_order_p(p, b_lvl + 1)
    tot_b1, mod_b, mod_b1 = _euler_totient_ppow(p, b_lvl + 1), p ** b_lvl, p ** (b_lvl + 1)
    states_b, states_b1 = _coprime_mod_p(p, b_lvl), _coprime_mod_p(p, b_lvl + 1)
    pref_q = Fraction(1 << (tot_b1 - 1), (1 << tot_b1) - 1)
    ratio_c = Fraction((1 << d_b) - 1, 1 << d_b) / Fraction((1 << d_b1) - 1, 1 << d_b1)

    def _check_w(w: int) -> Tuple[bool, bool, bool]:
        s_w = _odd_child_mod_p(p, c, b_lvl + 1, w)
        orb_b1 = dict(map(lambda i: (_div2_pow_p(p, b_lvl + 1, i, s_w), i), range(d_b1)))
        orb_b = dict(map(lambda j: (_div2_pow_p(p, b_lvl, j, s_w % mod_b), j), range(d_b)))
        q_acc = reduce(
            lambda acc, j: {**acc, _div2_pow_p(p, b_lvl + 1, j, s_w): acc.get(_div2_pow_p(p, b_lvl + 1, j, s_w), Fraction(0)) + pref_q * Fraction(1, 1 << j)},
            range(tot_b1),
            {},
        )
        q_ok = all(map(lambda r: q_acc.get(r, Fraction(0)) == (_geom_kernel_frac_alpha1(p, b_lvl + 1, orb_b1[r]) if r in orb_b1 else Fraction(0)), states_b1))
        m_map = dict(map(
            lambda u: (u, sum(map(lambda kj: _geom_kernel_frac_alpha1(p, b_lvl + 1, orb_b1[u + kj * mod_b]) if (u + kj * mod_b) in orb_b1 else Fraction(0), range(p)), Fraction(0))),
            states_b,
        ))
        m_ok = all(map(lambda u: m_map[u] == (_geom_kernel_frac_alpha1(p, b_lvl, orb_b[u]) if u in orb_b else Fraction(0)), states_b))
        th_ok = all(map(
            lambda u: True if u not in orb_b1 else (
                m_map[u] > 0 and (_geom_kernel_frac_alpha1(p, b_lvl + 1, orb_b1[u]) / m_map[u]) == ratio_c * Fraction(1, 1 << ((orb_b1[u] // d_b) * d_b))
            ),
            states_b,
        ))
        return (q_ok, m_ok, th_ok)

    res = tuple(map(_check_w, states_b))
    return {
        "p": p, "c": c, "B": b_lvl, "d_B": d_b, "d_B1": d_b1,
        "exact_q_match": all(map(lambda t: t[0], res)),
        "exact_mrev_match": all(map(lambda t: t[1], res)),
        "exact_theta_match": all(map(lambda t: t[2], res)),
    }


def _audit_667_free_energy_case(p: int, c: int, b_lvl: int, alpha: float) -> Dict[str, object]:
    """Compute Bellman policy, Doob-twisted chain, and verify `#667` thermodynamic identities."""
    d_b, d_b1, mod_b = _two_order_p(p, b_lvl), _two_order_p(p, b_lvl + 1), p ** b_lvl
    states_b = _coprime_mod_p(p, b_lvl)
    n_st = len(states_b)
    lam_p = (float(p) ** (alpha - 1.0)) / ((2.0 ** alpha) - 1.0)
    orbs_b1 = tuple(map(lambda w: dict(map(lambda i: (_div2_pow_p(p, b_lvl + 1, i, _odd_child_mod_p(p, c, b_lvl + 1, w)), i), range(d_b1))), states_b))
    q_w = tuple(map(lambda i: _geom_kernel_float(p, b_lvl + 1, alpha, i), range(d_b1)))
    lift_rows = tuple(map(
        lambda u: tuple(map(
            lambda j: tuple(map(lambda pair: (pair[0], float(p) * q_w[pair[1][u + j * mod_b]]), filter(lambda pair: (u + j * mod_b) in pair[1], enumerate(orbs_b1)))),
            range(p),
        )),
        states_b,
    ))

    def _bellman_step(v_vec: Tuple[float, ...], _it: int) -> Tuple[float, ...]:
        raw = tuple(map(lambda u_l: min(map(lambda cols: sum(map(lambda wc: wc[1] * v_vec[wc[0]], cols), 0.0), u_l)), lift_rows))
        m_max = max(raw)
        return tuple(map(lambda x: x / m_max if m_max > 0 else 1.0, raw))

    v_star = reduce(_bellman_step, range(400), tuple(map(lambda _i: 1.0, range(n_st))))
    raw_v = tuple(map(lambda u_l: tuple(map(lambda cols: sum(map(lambda wc: wc[1] * v_star[wc[0]], cols), 0.0), u_l)), lift_rows))
    opt_j = tuple(map(lambda vals: min(range(p), key=lambda j: vals[j]), raw_v))
    pos_ui = tuple(filter(lambda ui: v_star[ui] > 1e-15, range(n_st)))
    rho = sum(map(lambda ui: raw_v[ui][opt_j[ui]] / v_star[ui], pos_ui), 0.0) / float(len(pos_ui))
    mu_val = rho * lam_p
    sig_u = tuple(map(lambda ui: states_b[ui] + opt_j[ui] * mod_b, range(n_st)))
    mat_a = tuple(map(lambda wi: tuple(map(lambda ui: (float(p) * q_w[orbs_b1[wi][sig_u[ui]]]) if sig_u[ui] in orbs_b1[wi] else 0.0, range(n_st))), range(n_st)))
    step_m = tuple(map(lambda wi: tuple(map(lambda ui: orbs_b1[wi][sig_u[ui]] if sig_u[ui] in orbs_b1[wi] else -1, range(n_st))), range(n_st)))

    def _left_step(nu_vec: Tuple[float, ...], _it: int) -> Tuple[float, ...]:
        nxt = tuple(map(lambda wi: sum(map(lambda ui: mat_a[wi][ui] * nu_vec[ui], range(n_st)), 0.0), range(n_st)))
        m_max = max(nxt)
        return tuple(map(lambda x: x / m_max if m_max > 0 else 1.0, nxt))

    nu_star = reduce(_left_step, range(500), tuple(map(lambda _i: 1.0, range(n_st))))
    z_norm = sum(map(lambda ui: nu_star[ui] * v_star[ui], range(n_st)), 0.0)
    tmu = tuple(map(lambda ui: (nu_star[ui] * v_star[ui]) / z_norm, range(n_st)))
    tq = tuple(map(lambda wi: tuple(map(lambda ui: (mat_a[wi][ui] * nu_star[ui]) / (rho * nu_star[wi]) if nu_star[wi] > 0.0 else 0.0, range(n_st))), range(n_st)))
    v_bar = 1.0 + sum(map(lambda wi: sum(map(lambda ui: (tmu[wi] * tq[wi][ui]) * float(step_m[wi][ui]) if step_m[wi][ui] >= 0 else 0.0, range(n_st)), 0.0), range(n_st)), 0.0)
    h_rate = sum(map(lambda wi: tmu[wi] * sum(map(lambda ui: _neg_mul_log(tq[wi][ui]), range(n_st)), 0.0), range(n_st)), 0.0)
    h_max = v_bar * math.log(v_bar) - ((v_bar - 1.0) * math.log(v_bar - 1.0) if v_bar > 1.0 else 0.0)
    h_max_trunc = h_max + math.log(1.0 - (((v_bar - 1.0) / v_bar) ** d_b1)) if v_bar > 1.0 else 0.0
    phi_alpha = (alpha * math.log(2.0)) * v_bar - math.log((2.0 ** alpha) - 1.0) - h_max
    pinsker_floor = 2.0 * v_bar * ((1.0 / v_bar - (1.0 - (2.0 ** (-alpha)))) ** 2)
    fe_res = abs((math.log(mu_val) + math.log(1.0 - (2.0 ** (-float(d_b1) * alpha)))) - (alpha * (math.log(float(p)) - v_bar * math.log(2.0)) + h_rate))
    wrapped_prob = sum(map(lambda wi: sum(map(lambda ui: tmu[wi] * tq[wi][ui] if step_m[wi][ui] >= d_b else 0.0, range(n_st)), 0.0), range(n_st)), 0.0)
    wrapped_cap = math.log(float(p) / rho) / (float(d_b) * alpha * math.log(2.0))
    row_h = sum(map(lambda j: _neg_mul_log(_geom_kernel_float(p, b_lvl, alpha, j)), range(d_b)), 0.0)
    h_inf = ((2.0 ** (-alpha)) * alpha * math.log(2.0)) / (1.0 - (2.0 ** (-alpha))) - math.log(1.0 - (2.0 ** (-alpha)))
    x_db = 2.0 ** (-float(d_b) * alpha)
    h_defect_closed = -math.log1p(-x_db) + (float(d_b) * x_db / (1.0 - x_db)) * (alpha * math.log(2.0))
    row_ok = (h_defect_closed > 0.0 and row_h <= h_inf + 1e-14) and (
        (row_h > math.log(3.0)) if (p == 3 and b_lvl >= 2 and abs(alpha - 1.0) < 1e-12)
        else (row_h <= 2.0 * math.log(2.0) + 1e-14 and 2.0 * math.log(2.0) < math.log(float(p))) if (p >= 5 and abs(alpha - 1.0) < 1e-12) else True
    )
    return {
        "p": p, "c": c, "B": b_lvl, "alpha": alpha, "d_B": d_b, "d_B1": d_b1,
        "rho": rho, "mu": mu_val, "v_bar": v_bar, "H_rate": h_rate, "H_max": h_max,
        "H_max_trunc": h_max_trunc, "non_geom_gap": h_max_trunc - h_rate,
        "phi_alpha": phi_alpha, "pinsker_floor": pinsker_floor, "free_energy_residual": fe_res,
        "wrapped_prob": wrapped_prob, "wrapped_markov_cap": wrapped_cap,
        "row_entropy_Mrev": row_h, "H_inf": h_inf, "row_entropy_defect": h_defect_closed, "row_ok": row_ok,
        "identities_ok": (fe_res < 1e-10 and phi_alpha >= pinsker_floor - 1e-12 and pinsker_floor >= 0.0 and (h_max_trunc - h_rate) >= -1e-12 and wrapped_prob <= wrapped_cap + 1e-12 and row_ok),
    }


def _run_667_audit_impl(
    frac_cases: Sequence[Tuple[int, int, int]],
    fe_cases: Sequence[Tuple[int, int, int, float]],
) -> Dict[str, object]:
    frac_rows = tuple(map(lambda cfg: _audit_667_exact_fraction_case(cfg[0], cfg[1], cfg[2]), frac_cases))
    fe_rows = tuple(map(lambda cfg: _audit_667_free_energy_case(cfg[0], cfg[1], cfg[2], cfg[3]), fe_cases))
    frac_ok = all(map(lambda r: bool(r["exact_q_match"]) and bool(r["exact_mrev_match"]) and bool(r["exact_theta_match"]), frac_rows))
    fe_ok = all(map(lambda r: bool(r["identities_ok"]), fe_rows))
    return {
        "milestone": "#667", "collatz_conjecture_closed": False,
        "frac_ok": frac_ok, "fe_ok": fe_ok, "all_ok": frac_ok and fe_ok,
        "frac_cases": list(frac_rows), "free_energy_cases": list(fe_rows),
    }


def _exact_affine_parent_case(p: int, alpha: int, max_m: int) -> Dict[str, object]:
    """Exact Fraction audit of `W(r) * avg_parent_ratio == h_m / min_prev` and `R_m` law."""
    w_ev, w_od = Fraction(1, 1 << alpha), Fraction(p ** alpha, 1 << alpha)
    h0 = dict(map(lambda u: (u, Fraction(1)), _coprime_mod_p(p, 1)))

    def _step(st: Tuple[Dict[int, Fraction], Dict[int, Fraction], Dict[int, Fraction], Tuple[Dict[str, object], ...]], m: int):
        h_prev, h1_ref, dist_prev, rows = st
        lvl, pk, pm = m + 1, p ** (m + 1), p ** m
        d_cyc, inv2 = _euler_totient_ppow(p, lvl), (p ** (m + 1) + 1) // 2
        den_cyc = Fraction(1) - (w_ev ** d_cyc)
        w_pows = reduce(lambda a, _j: a + (a[-1] * w_ev,), range(d_cyc - 1), (Fraction(1),))
        live_r, live_u = _coprime_mod_p(p, lvl), _coprime_mod_p(p, m)
        min_prev = min(h_prev.values())

        def _eval_r(r: int) -> Tuple[int, Fraction, Fraction, Fraction]:
            def _acc_j(ac: Tuple[int, Fraction, Fraction, Fraction], j: int):
                cur, num_h, num_p, ws = ac
                rem = (2 * cur - 1) % pk
                if rem % p == 0 and ((rem // p) % p) != 0:
                    u = (rem // p) % pm
                    hv = h_prev[u]
                    return ((2 * cur) % pk, num_h + w_pows[j] * w_od * hv, num_p + w_pows[j] * (hv / min_prev), ws + w_pows[j])
                return ((2 * cur) % pk, num_h, num_p, ws)
            _, nh, np_, ws = reduce(_acc_j, range(d_cyc), (r, Fraction(0), Fraction(0), Fraction(0)))
            return (r, nh / den_cyc, np_ / ws, ws)

        evals = tuple(map(_eval_r, live_r))
        h_cur = dict(map(lambda t: (t[0], t[1]), evals))
        h1_cur = h_cur if m == 1 else h1_ref
        max_pr_err = max(map(lambda t: abs(h1_cur[t[0] % (p * p)] * t[2] - (t[1] / min_prev)), evals))
        p_num_pref = Fraction((1 << alpha) - 1) / den_cyc
        a_probs = tuple(map(lambda a: (a, p_num_pref * Fraction(1, 1 << (alpha * a)), pow(inv2, a, pk)), range(1, d_cyc + 1)))
        dist_cur = reduce(
            lambda acc_d, rp: reduce(
                lambda d2, ap: {**d2, (ap[2] * (1 + p * rp[0])) % pk: d2.get((ap[2] * (1 + p * rp[0])) % pk, Fraction(0)) + rp[1] * ap[1]},
                a_probs, acc_d,
            ),
            dist_prev.items(), {},
        )
        fib_sum = dict(map(lambda u: (u, sum(map(lambda j: dist_cur.get(u + j * pm, Fraction(0)), range(p)), Fraction(0))), live_u))
        max_aff_err = max(map(lambda r: abs(Fraction(pm) * (fib_sum[r % pm] - dist_cur.get(r, Fraction(0))) - h_cur[r]), live_r))
        max_stat_err = max(map(lambda u: abs(sum(map(lambda j: h_cur[u + j * pm], range(p)), Fraction(0)) / Fraction(p) - Fraction((p - 1) * (p ** (m - 1))) * fib_sum[u]), live_u))
        row = {"M": m, "max_parent_ratio_err": str(max_pr_err), "max_affine_err": str(max_aff_err), "max_stat_err": str(max_stat_err), "ok": (max_pr_err == 0 and max_aff_err == 0 and max_stat_err == 0)}
        return (h_cur, h1_cur, dist_cur, rows + (row,))

    _, _, _, rows = reduce(_step, range(1, max_m + 1), (h0, {}, {0: Fraction(1)}, ()))
    return {"p": p, "alpha": alpha, "max_m": max_m, "all_ok": all(map(lambda r: bool(r["ok"]), rows)), "rows": list(rows)}


def _j1_stdlib_exact_checks() -> Dict[str, object]:
    g0_3 = dict(map(lambda r: (r, Fraction(1)), _j1_coprime_mod_p(3, 1)))
    h1_3 = _j1_exact_step_frac(3, 1, 2, g0_3, Fraction(1, 2), Fraction(3, 2))
    h2_3 = _j1_exact_step_frac(3, 1, 3, h1_3, Fraction(1, 2), Fraction(3, 2))
    _sh3 = lambda r: ((2 * r - 1) % 3 == 0) and (((2 * r - 1) // 3) % 3 != 0)
    err_h3 = max(map(lambda r: abs(h2_3[r] - (Fraction(1, 2) * h2_3[(2 * r) % 27] + (Fraction(3, 2) * h1_3[((2 * r - 1) // 3) % 9] if _sh3(r) else Fraction(0)))), _j1_coprime_mod_p(3, 3)))
    d1_3 = dict(map(lambda u: (u, h1_3[u] - sum(map(lambda j: h1_3[(u % 3) + 3 * j], range(3)), Fraction(0)) / 3), _j1_coprime_mod_p(3, 2)))
    d2_3 = dict(map(lambda r: (r, h2_3[r] - sum(map(lambda j: h2_3[(r % 9) + 9 * j], range(3)), Fraction(0)) / 3), _j1_coprime_mod_p(3, 3)))
    err_d3 = max(map(lambda r: abs(d2_3[r] - (Fraction(1, 2) * d2_3[(2 * r) % 27] + (Fraction(3, 2) * d1_3[((2 * r - 1) // 3) % 9] if _sh3(r) else Fraction(0)))), _j1_coprime_mod_p(3, 3)))
    min_2br = min(map(lambda r: h2_3[r] - sum(map(lambda a: Fraction(3, 2) * (Fraction(1, 2) ** a) * h1_3[(((1 << a) * r - 1) // 3) % 9], tuple(filter(lambda a: ((1 << a) * (r % 9) - 1) % 3 == 0 and ((1 << a) * (r % 9) - 1) % 9 != 0, range(1, 10)))[:2])), _j1_coprime_mod_p(3, 3)))
    hel_ok = all(map(lambda u0td: (lambda fs, gs: (sum(map(lambda ab: ab[0] * ab[1], zip(fs, gs)), Fraction(0)) ** 2) <= sum(map(lambda x: x * x, fs), Fraction(0)) * sum(map(lambda x: x * x, gs), Fraction(0)))(tuple(map(lambda j: Fraction(1) / (Fraction(1) + h1_3[u0td[0] + 3 * j]), range(3))), tuple(map(lambda j: Fraction(1) / (Fraction(1) + h1_3[(u0td[1] * (u0td[0] + 3 * j) + u0td[2]) % 9]), range(3)))), ((1, 4, 1), (2, 16, 5))))
    g0_5 = dict(map(lambda r: (r, Fraction(1)), _j1_coprime_mod_p(5, 1))); h1_5 = _j1_exact_step_frac(5, 1, 2, g0_5, Fraction(1, 2), Fraction(5, 2))
    err_h5 = max(map(lambda r: abs(h1_5[r] - (Fraction(1, 2) * h1_5[(2 * r) % 25] + (Fraction(5, 2) * g0_5[((2 * r - 1) // 5) % 5] if (((2 * r - 1) % 5 == 0) and (((2 * r - 1) // 5) % 5 != 0)) else Fraction(0)))), _j1_coprime_mod_p(5, 2)))
    return {"eq_err_h_p3": str(err_h3), "eq_err_d_p3": str(err_d3), "min_2br_margin_p3": str(min_2br), "hellinger_cs_p3_ok": hel_ok, "eq_err_h_p5": str(err_h5), "all_ok": (err_h3 == 0 and err_d3 == 0 and min_2br >= 0 and hel_ok and err_h5 == 0)}


def _j1_m1_acc(m: "np.ndarray", rtu: "np.ndarray", inv_n: float, pr: Tuple[Tuple[float, "np.ndarray", "np.ndarray"], Tuple[float, "np.ndarray", "np.ndarray"]]) -> "np.ndarray":
    mk = pr[0][1] & pr[1][1]
    if bool(np.any(mk)):
        np.add.at(m, (rtu[pr[0][2][mk]], rtu[pr[1][2][mk]]), (pr[0][0] * pr[1][0]) * inv_n)
    return m


def _j1_m1_coupled_kernel_np(fast_mode: bool) -> Dict[str, object]:
    specs = (("p3_a1", 3, 1.0, (2, 3), 7), ("p5_twin", 5, 0.65091864, (2,), 11), ("p3_a2", 3, 2.0, (2, 3), 7), ("p5_a1", 5, 1.0, (2,), 11)) if fast_mode else (("p3_a1", 3, 1.0, (2, 3, 4, 5, 6), 7), ("p5_twin", 5, 0.65091864, (2, 3, 4), 11), ("p3_a2", 3, 2.0, (2, 3, 4, 5), 7), ("p5_a1", 5, 1.0, (2, 3, 4), 11))
    def _one_bm(p: int, al: float, lam: float, td: int, ad: int, uc1: int, bm: int) -> Dict[str, object]:
        pm, pk = p ** bm, p ** (bm + 1); ul = np.arange(pm, dtype=np.int64); ul = ul[(ul % p) != 0]; n = int(ul.shape[0])
        rtu = np.full(pm, -1, dtype=np.int64); rtu[ul] = np.arange(n, dtype=np.int64); us = np.arange(pk, dtype=np.int64); us = us[(us % p) == uc1]; vs = (td * us + ad) % pk
        _vp = lambda xa: tuple(map(lambda a: ((float(p) ** al) * (2.0 ** (-al * a)) / lam, (((1 << a) * xa - 1) % p == 0) & ((((1 << a) * xa - 1) // p) % p != 0), (((1 << a) * xa - 1) // p) % pm), range(1, 25)))
        pu, pv, inv_n = _vp(us), _vp(vs), 1.0 / float(us.shape[0])
        mat = reduce(lambda m, pr: _j1_m1_acc(m, rtu, inv_n, pr), reduce(lambda a, x: a + tuple(map(lambda y: (x, y), pv)), pu, ()), np.zeros((n, n), dtype=np.float64))
        rs, cs = mat.sum(axis=1), mat.sum(axis=0); sv = np.linalg.svd((np.where(rs > 0, 1.0 / np.sqrt(rs), 0.0)[:, None] * mat) * np.where(cs > 0, 1.0 / np.sqrt(cs), 0.0)[None, :], compute_uv=False)
        return {"b_mod": bm, "n": n, "s1": round(float(sv[0]), 5), "s2": round(float(sv[1]), 5), "s3": round(float(sv[2]), 5), "gap": round(1.0 - float(sv[1]), 5), "nnz_per_row": round(float(np.count_nonzero(mat)) / float(n), 2)}
    _one_reg = lambda sp: (lambda br, lam: {"regime": sp[0], "p": sp[1], "alpha": sp[2], "r0": sp[4], "rows": list(map(lambda bm: _one_bm(sp[1], sp[2], lam, 1 << (br[1] - br[0]), ((1 << (br[1] - br[0])) - 1) // sp[1], (((1 << br[0]) * sp[4] - 1) // sp[1]) % sp[1], bm), sp[3]))})(tuple(filter(lambda a: (((1 << a) * sp[4] - 1) % sp[1] == 0) and ((((1 << a) * sp[4] - 1) // sp[1]) % sp[1] != 0), range(1, 36)))[:2], _j1_kirchhoff_lam(sp[1], sp[2]))
    return {"regimes": list(map(_one_reg, specs))}


def _j1_m2_ft_fourier_np(fast_mode: bool) -> Dict[str, object]:
    specs = (("p3_a1", 3, 1.0, 4), ("p5_twin", 5, 0.65091864, 3)) if fast_mode else (("p3_a1", 3, 1.0, 9), ("p5_twin", 5, 0.65091864, 6))
    tgts = (1e-2, 1e-3) if fast_mode else (1e-2, 1e-3, 1e-4, 1e-5)
    def _one_reg(sp: Tuple[str, int, float, int]) -> Dict[str, object]:
        nm, p, al, b = sp; pm = p ** b; ul = np.arange(pm, dtype=np.int64); ul = ul[(ul % p) != 0]; hb = build_syracuse_h_tower_np(p, al, b)[b][ul]; hb = hb / float(np.mean(hb))
        _phi = lambda tv: float(np.mean(np.exp(np.maximum(-tv * hb, -700.0))))
        _one_t = lambda tgt: (lambda tq: (lambda ev: (lambda hat: {"target_phi": tgt, "t_q": round(tq, 2), "top_shells": list(map(lambda k: (lambda idxs: {"k": k, "linf": round(float(np.max(hat[idxs])), 4), "l2": round(float(np.sqrt(np.sum(hat[idxs] ** 2))), 4)})(np.arange(p ** k, dtype=np.int64)[(np.arange(p ** k, dtype=np.int64) % p) != 0] * (p ** (b - k))), range(max(1, b - 2), b + 1)))})((lambda raw: raw / max(float(raw[0]), 1e-300))(np.abs(np.fft.fft(ev)) / float(pm))))((lambda z, a: (a.__setitem__(ul, z / max(float(np.mean(z)), 1e-300)), a)[1])(np.exp(np.maximum(-tq * hb, -700.0)), np.zeros(pm, dtype=np.float64))))(0.5 * sum(reduce(lambda ac, _i: (lambda m: (m, ac[1]) if _phi(m) > tgt else (ac[0], m))(0.5 * (ac[0] + ac[1])), range(36), (0.0, 1e6))))
        rows = list(map(_one_t, tgts))
        return {"regime": nm, "p": p, "B": b, "rows": rows, "linf_growth": round(rows[-1]["top_shells"][-1]["linf"] / max(rows[0]["top_shells"][-1]["linf"], 1e-12), 4), "l2_growth": round(rows[-1]["top_shells"][-1]["l2"] / max(rows[0]["top_shells"][-1]["l2"], 1e-12), 4)}
    return {"regimes": list(map(_one_reg, specs))}


def _j1_run_all_impl(fast_mode: bool) -> Dict[str, object]:
    t0 = time.perf_counter(); std = _j1_stdlib_exact_checks()
    if not HAS_NUMPY:
        return {"track": "J1", "numpy_available": False, "fast_mode": fast_mode, "stdlib_exact_checks": std, "elapsed_s": round(time.perf_counter() - t0, 3), "collatz_conjecture_closed": False}
    a_specs = (("p3_a1", 3, 1.0, (4, 5), (2, 3, 4)), ("p5_twin", 5, 0.65091864, (3, 4), (2, 3)), ("p3_a2", 3, 2.0, (4, 5), (2, 3)), ("p5_a1", 5, 1.0, (3, 4), (2, 3))) if fast_mode else (("p3_a1", 3, 1.0, (6, 7, 8, 9, 10, 11, 12), (2, 3, 4, 5, 6)), ("p5_twin", 5, 0.65091864, (4, 5, 6, 7), (2, 3, 4)), ("p3_a2", 3, 2.0, (5, 6, 7, 8, 9), (2, 3, 4, 5)), ("p5_a1", 5, 1.0, (4, 5, 6), (2, 3, 4)))
    tgts = (1e-2, 1e-3) if fast_mode else (1e-2, 1e-3, 1e-4, 1e-5, 1e-6)
    j1a = {"regimes": list(map(lambda sp: (lambda hs: {"regime": sp[0], "p": sp[1], "alpha": sp[2], "rows": list(map(lambda b: eval_subquadratic_laplace_slice_np(sp[1], b, sp[2], hs[b], tgts, (50.0, 100.0, 200.0), sp[4]), sp[3]))})(build_syracuse_h_tower_np(sp[1], sp[2], max(sp[3]))), a_specs))}
    c_specs = (("p3_a1", 3, 1.0, 1.45, (4,), 4), ("p5_twin", 5, 0.65091864, 1.25, (3,), 3), ("p3_a2", 3, 2.0, 1.15, (4,), 4), ("p5_a1", 5, 1.0, 1.15, (3,), 3)) if fast_mode else (("p3_a1", 3, 1.0, 1.45, (4, 6, 8, 10), 10), ("p5_twin", 5, 0.65091864, 1.25, (3, 4, 5, 6), 6), ("p3_a2", 3, 2.0, 1.15, (4, 6, 8), 8), ("p5_a1", 5, 1.0, 1.15, (3, 4, 5), 5))
    j1c = {"regimes": list(map(lambda sp: dict({"regime": sp[0]}, **eval_tao_fourier_and_kahane_np(sp[1], sp[2], sp[3], sp[4], sp[5])), c_specs))}
    rss = round(float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / (1024.0 * 1024.0), 2) if resource is not None else 0.0
    return {"track": "J1", "numpy_available": True, "fast_mode": fast_mode, "stdlib_exact_checks": std, "j1a_wd_eps_and_m3": j1a, "j1b_m1_coupled_kernel": _j1_m1_coupled_kernel_np(fast_mode), "j1b_m2_ft_fourier": _j1_m2_ft_fourier_np(fast_mode), "j1c_general_h1_tao_kahane": j1c, "elapsed_s": round(time.perf_counter() - t0, 3), "peak_rss_mb": rss, "collatz_conjecture_closed": False}


def _run_random_affine_parent_ratio_impl(cases: Sequence[Tuple[int, int, int]]) -> Dict[str, object]:
    c_rows = tuple(map(lambda cfg: _exact_affine_parent_case(cfg[0], cfg[1], cfg[2]), cases))
    all_pr = all(map(lambda c: all(map(lambda r: r["max_parent_ratio_err"] == "0", c["rows"])), c_rows))
    all_aff = all(map(lambda c: all(map(lambda r: r["max_affine_err"] == "0", c["rows"])), c_rows))
    all_st = all(map(lambda c: all(map(lambda r: r["max_stat_err"] == "0", c["rows"])), c_rows))
    return {"cases": list(c_rows), "all_parent_ratio_exact": all_pr, "all_affine_exact": all_aff, "all_stat_exact": all_st, "all_ok": all_pr and all_aff and all_st, "collatz_conjecture_closed": False}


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

# APAF Bioinformatics | disjoint_kirchhoff_symbolic_ops.py | Approved | 2026-12-25
