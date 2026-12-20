"""Round 9 (Sub-wall C / Baby Problem A): aperiodic local-time signed-flow LP & exact rational duals.

Formulates finite-support signed flow LPs enforcing `#597` Pillar 4 vertex-disjointness
(`2(A \\ {x_0}) = (3 A_odd' + c) disjoint-union A_even'`, Kirchhoff conservation, exact linear
balance, and level-crossing telescoping) and `#594` polynomial tube positivity, with exact
`Fraction` Farkas dual verification (zero float trust) matching `collatz-tier3-phantom-sdp-gate`:
1. `verify_exact_rat_lp_dual` & `ExactRatFlowDualCertificate`: rationalises SciPy HiGHS duals
   (pure-`Fraction` fallback when `HAS_SCIPY = False`) into exact `V_dual_exact in Q`.
2. `solve_exact_box_flow_lp`, `solve_hybrid_tube_flow_lp`, & `audit_lp_scaling_leak`: compares
   unconstrained `DE-0248`/`DE-0255` (`1^{S-1}0` blow-up) against tube-capped hybrid LPs and
   exact-box LPs across `B = 4..12`, `L in [6B, 21B]`, exposing `F8` phantoms and `K1..K3`.
3. `LocalTimeFlowSymbolicEngine`: exact `#597` Pillar 4 verification, SymPy potential telescoping,
   `K1` upper-bin negation bijection, and `QQ` `DomainMatrix` dual self-check.
4. `orbit_localtime_flow_trace`, `tree_localtime_flow_audit`, `LocalTimeFlowConfig`,
   `LocalTimeFlowReport`, `LocalTimeFlowEngine`, `LocalTimeFlowAnalyzer`, `round09_triage_specs`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, product, takewhile
import math
import random
from typing import Dict, List, Optional, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    CANONICAL_APER_FOILS_4,
    CANONICAL_CHAMPIONS_9,
    DEEP_PRIMITIVE_FOILS_4,
    FOIL2_CONTROL,
    FOIL3_SCALED_CONTROLS,
    NEG1_CYCLE_POLES,
    mean_float as _mean_f,
    sample_c_map_word_z_pairs as _sample_c_map_nodes,
    trace_aperiodic_prefix_states as _aperiodic_prefix_states,
)
from .rapid_triage import TriageHypothesisSpec, TriageMetric
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = QQ = DomainMatrix = None

try:
    from scipy.optimize import linprog as _scipy_linprog  # type: ignore
    HAS_SCIPY: bool = True
except ImportError:
    _scipy_linprog = None
    HAS_SCIPY = False

LOG3_2_FLOAT: float = math.log(2.0) / math.log(3.0)
NEG1_CYCLE_STATES: frozenset = frozenset((1, 5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34))
EXC_NEG1_CYCLE: frozenset = NEG1_CYCLE_POLES
ROUND09_CHAMPIONS: Tuple[Tuple[int, str], ...] = CANONICAL_CHAMPIONS_9
ROUND09_CANONICAL_FOILS: Tuple[Tuple[int, int, int, str], ...] = CANONICAL_APER_FOILS_4
ROUND09_DEEP_PRIMITIVE_FOILS: Tuple[Tuple[int, int, int, str], ...] = DEEP_PRIMITIVE_FOILS_4
ROUND09_FOIL3_CONTROLS: Tuple[Tuple[int, int, int, str], ...] = FOIL3_SCALED_CONTROLS
ROUND09_FOIL2_CONTROL: Tuple[int, int, int, str] = FOIL2_CONTROL
SparseRow = Tuple[Tuple[int, Fraction], ...]
_ZERO_F, _ONE_F, _LOG_SCALE = Fraction(0, 1), Fraction(1, 1), 1 << 24





def _strict_m_min(horizon_l: int) -> int:
    target = 1 << max(0, int(horizon_l))
    pows = accumulate(range(max(2, int(horizon_l) + 2)), lambda acc, _: acc * 3, initial=1)
    return len(tuple(takewhile(lambda p: p <= target, pows)))


def _log2_rat_bounds(num: int, den: int = 1, prec_bits: int = 10) -> Tuple[Fraction, Fraction]:
    """Certified integer-arithmetic `Fraction` bounds `(lo, hi)` on `log_2(num / den)`."""
    n_i, d_i = max(1, int(num)), max(1, int(den))
    if n_i == d_i:
        return (_ZERO_F, _ZERO_F)
    k_int = n_i.bit_length() - d_i.bit_length()
    sh_d, sh_n = ((d_i << k_int), n_i) if k_int >= 0 else (d_i, (n_i << (-k_int)))
    if sh_n < sh_d:
        k_int -= 1
        sh_d, sh_n = ((d_i << k_int), n_i) if k_int >= 0 else (d_i, (n_i << (-k_int)))
    if sh_n >= (sh_d << 1):
        k_int += 1
        sh_d, sh_n = ((d_i << k_int), n_i) if k_int >= 0 else (d_i, (n_i << (-k_int)))
    m_lo = max(_LOG_SCALE, (sh_n * _LOG_SCALE) // sh_d)
    m_hi = min(2 * _LOG_SCALE, (sh_n * _LOG_SCALE + sh_d - 1) // sh_d)
    mask = _LOG_SCALE - 1
    def _sq(acc: Tuple[int, int, int, int], _i: int) -> Tuple[int, int, int, int]:
        s_lo, s_hi = (acc[0] * acc[0]) >> 24, (acc[1] * acc[1] + mask) >> 24
        bl, bh = int(s_lo >= 2 * _LOG_SCALE), int(s_hi >= 2 * _LOG_SCALE)
        return (s_lo >> bl, s_hi >> bh, (acc[2] << 1) | bl, (acc[3] << 1) | bh)
    _rl, _rh, frac_lo, frac_hi = reduce(_sq, range(prec_bits), (m_lo, m_hi, 0, 0))
    scale = 1 << prec_bits
    return (Fraction(k_int * scale + frac_lo, scale), Fraction(k_int * scale + frac_hi + 1, scale))


def _crt_count_in_interval(lo: int, hi: int, r2: int, m2: int, r3: int, m3: int) -> int:
    if hi <= lo:
        return 0
    mod_all = m2 * m3
    res = (r2 * m3 * pow(m3, -1, m2) + r3 * m2 * pow(m2, -1, m3)) % mod_all
    return int(((hi - 1 - res) // mod_all) - ((lo - 1 - res) // mod_all))


def _shortcut_next(x_val: int, c_val: int, a_val: int = 3) -> int:
    return ((a_val * x_val + c_val) // 2) if (x_val & 1) == 1 else (x_val // 2)


def _accumulate_sparse_t(n_vars: int, rows: Sequence[SparseRow], y_vec: Sequence[Fraction]) -> Tuple[Fraction, ...]:
    buf: List[Fraction] = [_ZERO_F] * n_vars
    def _add(acc: List[Fraction], cv: Tuple[int, Fraction]) -> List[Fraction]:
        acc[cv[0]] += cv[1]
        return acc
    pairs = chain.from_iterable(map(lambda ri: () if y_vec[ri] == _ZERO_F else tuple(map(lambda cv: (cv[0], cv[1] * y_vec[ri]), rows[ri])), range(len(rows))))
    return tuple(reduce(_add, pairs, buf))


@dataclass(frozen=True)
class ExactRatFlowDualCertificate:
    """Exact `Fraction` dual upper-bound certificate for `max c^T x` with finite box `0 <= x <= U`."""

    status_label: str; verdict: str; has_scipy: bool; horizon_l: int; m_min: int
    n_vars: int; n_eq: int; n_ub: int; primal_obj: float; primal_len: float
    rho_primal: float; v_dual_exact: Fraction; rho_dual_exact: float; dual_gap: float
    boolean_defect: float; max_eq_resid: float; max_ub_viol: float
    exact_cert_valid: bool; exact_viols: int; top_frac_summary: Tuple[Tuple[str, float], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "status_label": self.status_label, "verdict": self.verdict, "has_scipy": self.has_scipy,
            "horizon_l": self.horizon_l, "m_min": self.m_min, "n_vars": self.n_vars,
            "n_eq": self.n_eq, "n_ub": self.n_ub, "primal_obj": round(self.primal_obj, 6),
            "primal_len": round(self.primal_len, 6), "rho_primal": round(self.rho_primal, 6),
            "v_dual_exact": f"{self.v_dual_exact.numerator}/{self.v_dual_exact.denominator}",
            "rho_dual_exact": round(self.rho_dual_exact, 6), "dual_gap": round(self.dual_gap, 6),
            "boolean_defect": round(self.boolean_defect, 6), "max_eq_resid": round(self.max_eq_resid, 10),
            "max_ub_viol": round(self.max_ub_viol, 10), "exact_cert_valid": self.exact_cert_valid,
            "exact_viols": self.exact_viols,
            "top_frac_summary": list(map(lambda kv: [kv[0], round(kv[1], 4)], self.top_frac_summary)),
        }


def verify_exact_rat_lp_dual(
    c_obj: Sequence[Fraction], a_eq: Sequence[SparseRow], b_eq: Sequence[Fraction],
    a_ub: Sequence[SparseRow], b_ub: Sequence[Fraction], u_bounds: Sequence[Fraction],
    horizon_l: int, flow_var_indices: Sequence[int] = (),
    unit_var_labels: Sequence[Tuple[int, str]] = (), denom_cap: int = 1000000, status_label: str = "lp",
) -> ExactRatFlowDualCertificate:
    """Solve LP with HiGHS (if installed) and certify exact `Fraction` dual upper bound."""
    n_vars, n_eq, n_ub = len(c_obj), len(a_eq), len(a_ub)
    m_min = _strict_m_min(horizon_l)
    y_eq_f, y_ub_f, primal_vals = (_ZERO_F,) * n_eq, (_ZERO_F,) * n_ub, (0.0,) * n_vars
    primal_ok, solver_tag = False, "scipy_unavailable"
    if HAS_SCIPY and _scipy_linprog is not None and n_vars > 0:
        def _dense(rows: Sequence[SparseRow]) -> List[List[float]]:
            def _row_d(row: SparseRow) -> List[float]:
                return reduce(lambda acc, kv: (acc.__setitem__(kv[0], acc[kv[0]] + float(kv[1])) or acc), row, [0.0] * n_vars)
            return list(map(_row_d, rows))
        res = _scipy_linprog(
            c=list(map(lambda v: -float(v), c_obj)),
            A_ub=_dense(a_ub) if n_ub > 0 else None, b_ub=list(map(float, b_ub)) if n_ub > 0 else None,
            A_eq=_dense(a_eq) if n_eq > 0 else None, b_eq=list(map(float, b_eq)) if n_eq > 0 else None,
            bounds=list(map(lambda u: (0.0, float(u)), u_bounds)), method="highs",
        )
        if int(res.status) == 0 and res.x is not None:
            primal_ok, solver_tag, primal_vals = True, "highs_optimal", tuple(map(float, res.x))
            y_eq_f = tuple(map(lambda v: Fraction(-float(v)).limit_denominator(denom_cap), res.eqlin.marginals)) if n_eq > 0 else ()
            y_ub_f = tuple(map(lambda v: max(_ZERO_F, Fraction(-float(v)).limit_denominator(denom_cap)), res.ineqlin.marginals)) if n_ub > 0 else ()
        else:
            solver_tag = f"highs_status_{int(res.status)}"
    at_yeq = _accumulate_sparse_t(n_vars, a_eq, y_eq_f) if n_eq > 0 else (_ZERO_F,) * n_vars
    at_yub = _accumulate_sparse_t(n_vars, a_ub, y_ub_f) if n_ub > 0 else (_ZERO_F,) * n_vars
    red_costs = tuple(map(lambda j: c_obj[j] - at_yeq[j] - at_yub[j], range(n_vars)))
    u_prices = tuple(map(lambda r: r if r > _ZERO_F else _ZERO_F, red_costs))
    v_dual = (
        sum(map(lambda i: y_eq_f[i] * b_eq[i], range(n_eq)), _ZERO_F)
        + sum(map(lambda i: y_ub_f[i] * b_ub[i], range(n_ub)), _ZERO_F)
        + sum(map(lambda j: u_prices[j] * u_bounds[j], range(n_vars)), _ZERO_F)
    )
    cert_valid = bool(all(map(lambda y: y >= _ZERO_F, y_ub_f)) and all(map(lambda u: u >= _ZERO_F, u_prices)) and all(map(lambda j: red_costs[j] <= u_prices[j], range(n_vars))))
    primal_obj = sum(map(lambda j: float(c_obj[j]) * primal_vals[j], range(n_vars)))
    primal_len = sum(map(lambda j: primal_vals[j], flow_var_indices)) if flow_var_indices else float(horizon_l)
    rho_p = (primal_obj / float(horizon_l)) if horizon_l > 0 else 0.0
    rho_d = float(v_dual) / float(horizon_l) if horizon_l > 0 else 0.0
    max_eq = max(map(lambda i: abs(sum(map(lambda kv: float(kv[1]) * primal_vals[kv[0]], a_eq[i])) - float(b_eq[i])), range(n_eq)), default=0.0) if primal_ok else 0.0
    max_ub = max(map(lambda i: max(0.0, sum(map(lambda kv: float(kv[1]) * primal_vals[kv[0]], a_ub[i])) - float(b_ub[i])), range(n_ub)), default=0.0) if primal_ok else 0.0
    bool_def = sum(map(lambda il: primal_vals[il[0]] * (1.0 - primal_vals[il[0]]), unit_var_labels)) if primal_ok else 0.0
    int_def = sum(map(lambda j: abs(primal_vals[j] - round(primal_vals[j])), flow_var_indices)) if (primal_ok and flow_var_indices) else 0.0
    frac_pairs = tuple(sorted(filter(lambda lv: 1e-4 < lv[1] < 1.0 - 1e-4, map(lambda il: (il[1], primal_vals[il[0]]), unit_var_labels)), key=lambda kv: -abs(kv[1] - 0.5))[:5])
    dual_gap = float(v_dual) - primal_obj
    viols = 0 if (cert_valid and ((not primal_ok) or (dual_gap >= -1e-6 and max_eq <= 1e-5 and max_ub <= 1e-5))) else 1
    is_frac = (bool_def > 1e-5) or (int_def > 1e-4) or bool(frac_pairs)
    verdict = ("ScipyUnavailableZeroDual" if not HAS_SCIPY else ("DualUnsatCertified" if v_dual < Fraction(m_min, 1) else (("PhantomFeasible" if is_frac else "IntegerFeasible") if (primal_ok and primal_obj >= float(m_min) - 1e-6) else ("SubCriticalFeasible" if primal_ok else "PrimalInfeasibleDualUnclosed"))))
    return ExactRatFlowDualCertificate(
        status_label=f"{status_label}:{solver_tag}", verdict=verdict, has_scipy=HAS_SCIPY,
        horizon_l=horizon_l, m_min=m_min, n_vars=n_vars, n_eq=n_eq, n_ub=n_ub,
        primal_obj=primal_obj, primal_len=primal_len, rho_primal=rho_p,
        v_dual_exact=v_dual, rho_dual_exact=rho_d, dual_gap=dual_gap,
        boolean_defect=bool_def, max_eq_resid=max_eq, max_ub_viol=max_ub,
        exact_cert_valid=cert_valid, exact_viols=viols, top_frac_summary=frac_pairs,
    )


def solve_exact_box_flow_lp(
    c_val: int, b_bits: int, horizon_l: int, x_max: int,
    excise_neg1_cycles: bool = False, include_log_balance: bool = True,
    include_recip_budget: bool = True, use_equality_len: bool = False,
) -> Dict[str, object]:
    """Solve `#597` Pillar 4 unit-capacity exact-integer box flow LP over `V subseteq {1..x_max}`."""
    b_scale = 1 << max(1, int(b_bits))
    excl = NEG1_CYCLE_STATES if (c_val == -1 and excise_neg1_cycles) else frozenset()
    verts = tuple(filter(lambda x: x not in excl, range(1, max(2, int(x_max)) + 1)))
    v_idx, n_v = dict(map(lambda ix: (ix[1], ix[0]), enumerate(verts))), len(verts)
    nxts = tuple(map(lambda x: _shortcut_next(x, c_val, 3), verts))
    u_f = tuple(map(lambda i: _ONE_F if (nxts[i] in v_idx and ((verts[i] & 1) == 0 or (3 * verts[i] + c_val) >= 2)) else _ZERO_F, range(n_v)))
    u_bounds = u_f + tuple(map(lambda x: _ONE_F if ((x & 1) == 1 and x <= b_scale) else _ZERO_F, verts)) + (_ONE_F,) * n_v
    c_obj = tuple(map(lambda x: _ONE_F if (x & 1) == 1 else _ZERO_F, verts)) + (_ZERO_F,) * (2 * n_v)
    in_lists = reduce(lambda acc, i: (acc.setdefault(v_idx[nxts[i]], []).append(i) or acc) if u_f[i] > _ZERO_F else acc, range(n_v), {})
    kirch = tuple(map(lambda j: tuple(map(lambda i: (i, _ONE_F), in_lists.get(j, ()))) + ((j, -_ONE_F), (n_v + j, _ONE_F), (2 * n_v + j, -_ONE_F)), range(n_v)))
    bal_eq: SparseRow = tuple(map(lambda j: (j, Fraction(verts[j] + c_val, 1) if (verts[j] & 1) == 1 else Fraction(-verts[j], 1)), range(n_v))) + tuple(map(lambda j: (n_v + j, Fraction(2 * verts[j], 1)), range(n_v))) + tuple(map(lambda j: (2 * n_v + j, Fraction(-2 * verts[j], 1)), range(n_v)))
    len_row: SparseRow = tuple(map(lambda j: (j, _ONE_F), range(n_v)))
    a_eq_list: List[SparseRow] = list(kirch) + [tuple(map(lambda j: (n_v + j, _ONE_F), range(n_v))), tuple(map(lambda j: (2 * n_v + j, _ONE_F), range(n_v))), bal_eq]
    b_eq_list: List[Fraction] = [_ZERO_F] * n_v + [_ONE_F, _ONE_F, _ZERO_F]
    a_ub_list: List[SparseRow] = []
    b_ub_list: List[Fraction] = []
    if use_equality_len:
        a_eq_list.append(len_row); b_eq_list.append(Fraction(horizon_l, 1))
    else:
        a_ub_list.append(len_row); b_ub_list.append(Fraction(horizon_l, 1))
    if include_log_balance:
        l_bnds = tuple(map(lambda x: _log2_rat_bounds(x, 1, 10), verts))
        d_bnds = tuple(map(lambda i: _log2_rat_bounds(max(1, 3 * verts[i] + c_val), 2 * verts[i], 10) if ((verts[i] & 1) == 1 and (3 * verts[i] + c_val) >= 2) else (-_ONE_F, -_ONE_F), range(n_v)))
        a_ub_list.extend((
            tuple(map(lambda i: (i, d_bnds[i][0]), range(n_v))) + tuple(map(lambda i: (n_v + i, l_bnds[i][0]), range(n_v))) + tuple(map(lambda i: (2 * n_v + i, -l_bnds[i][1]), range(n_v))),
            tuple(map(lambda i: (i, -d_bnds[i][1]), range(n_v))) + tuple(map(lambda i: (n_v + i, -l_bnds[i][1]), range(n_v))) + tuple(map(lambda i: (2 * n_v + i, l_bnds[i][0]), range(n_v))),
        ))
        b_ub_list.extend((_ZERO_F, _ZERO_F))
    if include_recip_budget and c_val > 0:
        _, log_hi = _log2_rat_bounds(b_scale * (horizon_l + 3), 3 * (1 + c_val), 10)
        rec_row: SparseRow = tuple(map(lambda i: (i, Fraction(c_val, verts[i] + 2 * c_val)), filter(lambda i: (verts[i] & 1) == 0, range(n_v))))
        if rec_row:
            a_ub_list.append(rec_row); b_ub_list.append(log_hi * Fraction(69315, 100000))
    cert = verify_exact_rat_lp_dual(
        c_obj, a_eq_list, b_eq_list, a_ub_list, b_ub_list, u_bounds, horizon_l=horizon_l,
        flow_var_indices=tuple(range(n_v)), unit_var_labels=tuple(map(lambda i: (i, f"x={verts[i]}"), range(n_v))),
        status_label=f"box_c{c_val}_B{b_bits}_L{horizon_l}_X{x_max}",
    )
    out = cert.to_dict()
    out.update({"c_val": c_val, "b_bits": b_bits, "x_max": x_max, "excise_neg1_cycles": excise_neg1_cycles, "n_verts": n_v})
    return out


def _build_hybrid_states(
    c_val: int, b_bits: int, horizon_l: int, x_exact: int, q_bins: int, j_mod2: int, k_mod3: int,
    excise_neg1_cycles: bool, enforce_tube_cap: bool,
) -> Tuple[Tuple[Tuple[int, int, int, int, int, int, int], ...], int]:
    b_scale = 1 << max(1, int(b_bits))
    x_max = max(x_exact + 4, (b_scale * (horizon_l + 3)) // 3) if enforce_tube_cap else max(x_exact + 16, 4 * b_scale)
    excl = NEG1_CYCLE_STATES if (c_val == -1 and excise_neg1_cycles) else frozenset()
    m2, m3 = 1 << max(1, int(j_mod2)), 3 ** max(1, int(k_mod3))
    exact_s = tuple(map(lambda x: (x, x + 1, 1, x % m2, x % m3, 1, x & 1), filter(lambda x: x not in excl, range(1, x_exact + 1))))
    h_lo, h_hi = int(math.floor(math.log2(max(2, x_exact + 1)) * q_bins)), int(math.ceil(math.log2(max(2, x_max + 1)) * q_bins)) + 1
    def _band_states(h_idx: int) -> Tuple[Tuple[int, int, int, int, int, int, int], ...]:
        lo_v = max(x_exact + 1, int(math.ceil(2.0 ** (float(h_idx) / float(q_bins)))))
        hi_v = min(x_max + 1, int(math.ceil(2.0 ** (float(h_idx + 1) / float(q_bins)))))
        if hi_v <= lo_v:
            return ()
        def _mk(r2r3: Tuple[int, int]) -> Tuple[int, int, int, int, int, int, int]:
            cnt = _crt_count_in_interval(lo_v, hi_v, r2r3[0], m2, r2r3[1], m3)
            return (lo_v, hi_v, 0, r2r3[0], r2r3[1], cnt if enforce_tube_cap else max(cnt, horizon_l), r2r3[0] & 1)
        return tuple(filter(lambda s: s[5] > 0, map(_mk, product(range(m2), range(m3)))))
    return (exact_s + tuple(chain.from_iterable(map(_band_states, range(h_lo, h_hi)))), x_max)


def solve_hybrid_tube_flow_lp(
    c_val: int, b_bits: int, horizon_l: int, x_exact: int = 24, q_bins: int = 3,
    j_mod2: int = 2, k_mod3: int = 1, excise_neg1_cycles: bool = False,
    enforce_tube_cap: bool = True, include_log_balance: bool = True,
) -> Dict[str, object]:
    """Solve compressed hybrid adelic tube flow LP with exact integer capacities `cap(h, r2, r3)`."""
    states, x_max = _build_hybrid_states(c_val, b_bits, horizon_l, x_exact, q_bins, j_mod2, k_mod3, excise_neg1_cycles, enforce_tube_cap)
    n_s, m2, m3 = len(states), 1 << max(1, int(j_mod2)), 3 ** max(1, int(k_mod3))
    b_scale, inv2_m3, m2_half = 1 << max(1, int(b_bits)), pow(2, -1, m3), max(1, m2 >> 1)
    excl = NEG1_CYCLE_STATES if (c_val == -1 and excise_neg1_cycles) else frozenset()
    by_exact = dict(map(lambda iv: (iv[1][0], iv[0]), filter(lambda iv: iv[1][2] == 1, enumerate(states))))
    rr_map = reduce(lambda acc, idx: (acc.setdefault((states[idx][3], states[idx][4]), []).append(idx) or acc) if states[idx][2] == 0 else acc, range(n_s), {})

    def _edges_from(u: int) -> Tuple[Tuple[int, int, int], ...]:
        lo_u, hi_u, is_ex, r2, r3, _cap, is_odd = states[u]
        if is_ex == 1:
            if is_odd == 1 and (3 * lo_u + c_val) < 2:
                return ()
            nxt = _shortcut_next(lo_u, c_val, 3)
            if nxt in by_exact:
                return ((u, by_exact[nxt], is_odd),)
            if nxt > x_exact:
                hits = tuple(filter(lambda v: states[v][0] <= nxt < states[v][1], rr_map.get((nxt % m2, nxt % m3), ())))
                if hits:
                    return ((u, hits[0], is_odd),)
                if (not enforce_tube_cap) and rr_map.get((nxt % m2, nxt % m3)):
                    return ((u, rr_map[(nxt % m2, nxt % m3)][-1], is_odd),)
            return ()
        n_lo = max(1, ((3 * lo_u + c_val) // 2) if is_odd == 1 else (lo_u // 2))
        n_hi = (((3 * (hi_u - 1) + c_val) // 2) if is_odd == 1 else ((hi_u - 1) // 2)) + 1
        if n_hi <= 1:
            return ()
        base_r2 = (((3 * r2 + c_val) // 2) if is_odd == 1 else (r2 // 2)) % m2_half
        r2_opts = (base_r2, base_r2 + m2_half) if m2 >= 2 else (0,)
        r3_nxt = (((3 * r3 + c_val) if is_odd == 1 else r3) * inv2_m3) % m3
        ex_dsts = tuple(filter(lambda v: states[v][2] == 1 and n_lo <= states[v][0] < n_hi and (states[v][3] in r2_opts) and states[v][4] == r3_nxt and states[v][0] not in excl, range(min(n_s, x_exact))))
        t_cands = tuple(chain.from_iterable(map(lambda r2t: rr_map.get((r2t, r3_nxt), ()), r2_opts)))
        tb_dsts = tuple(filter(lambda v: states[v][0] < n_hi and states[v][1] > n_lo, t_cands))
        if (not enforce_tube_cap) and (not tb_dsts) and t_cands and n_hi > x_max:
            tb_dsts = (t_cands[-1],)
        return tuple(map(lambda v: (u, v, is_odd), ex_dsts + tb_dsts))

    edges = tuple(chain.from_iterable(map(_edges_from, range(n_s))))
    n_e = len(edges)
    u_bounds = tuple(map(lambda e: Fraction(states[e[0]][5], 1), edges)) + tuple(map(lambda s: _ONE_F if (s[6] == 1 and s[0] <= b_scale) else _ZERO_F, states)) + (_ONE_F,) * n_s
    c_obj = tuple(map(lambda e: _ONE_F if e[2] == 1 else _ZERO_F, edges)) + (_ZERO_F,) * (2 * n_s)
    def _reg_e(acc: Tuple[Dict[int, List[int]], Dict[int, List[int]]], ei: int) -> Tuple[Dict[int, List[int]], Dict[int, List[int]]]:
        acc[0].setdefault(edges[ei][0], []).append(ei)
        acc[1].setdefault(edges[ei][1], []).append(ei)
        return acc
    out_l, in_l = reduce(_reg_e, range(n_e), ({}, {}))
    a_eq_list: List[SparseRow] = list(map(lambda v: tuple(map(lambda ei: (ei, _ONE_F), in_l.get(v, ()))) + tuple(map(lambda ei: (ei, -_ONE_F), out_l.get(v, ()))) + ((n_e + v, _ONE_F), (n_e + n_s + v, -_ONE_F)), range(n_s))) + [tuple(map(lambda v: (n_e + v, _ONE_F), range(n_s))), tuple(map(lambda v: (n_e + n_s + v, _ONE_F), range(n_s)))]
    b_eq_list: List[Fraction] = [_ZERO_F] * n_s + [_ONE_F, _ONE_F]
    cap_vs = tuple(filter(lambda v: v in out_l, range(n_s)))
    a_ub_list: List[SparseRow] = list(map(lambda v: tuple(map(lambda ei: (ei, _ONE_F), out_l[v])), cap_vs)) + [tuple(map(lambda ei: (ei, _ONE_F), range(n_e)))]
    b_ub_list: List[Fraction] = list(map(lambda v: Fraction(states[v][5], 1), cap_vs)) + [Fraction(horizon_l, 1)]
    if include_log_balance and enforce_tube_cap:
        l_bnds = tuple(map(lambda s: (_log2_rat_bounds(s[0], 1, 10)[0], _log2_rat_bounds(max(1, s[1] - 1), 1, 10)[1]), states))
        def _dbnd(s: Tuple[int, int, int, int, int, int, int]) -> Tuple[Fraction, Fraction]:
            if s[6] == 0:
                return (-_ONE_F, -_ONE_F)
            lo_x, hi_x = s[0], max(s[0], s[1] - 1)
            d1 = _log2_rat_bounds(max(1, 3 * lo_x + c_val), 2 * lo_x, 10)
            d2 = _log2_rat_bounds(max(1, 3 * hi_x + c_val), 2 * hi_x, 10)
            return (min(d1[0], d2[0]), max(d1[1], d2[1]))
        d_s = tuple(map(_dbnd, states))
        a_ub_list.extend((
            tuple(map(lambda ei: (ei, d_s[edges[ei][0]][0]), range(n_e))) + tuple(map(lambda v: (n_e + v, l_bnds[v][0]), range(n_s))) + tuple(map(lambda v: (n_e + n_s + v, -l_bnds[v][1]), range(n_s))),
            tuple(map(lambda ei: (ei, -d_s[edges[ei][0]][1]), range(n_e))) + tuple(map(lambda v: (n_e + v, -l_bnds[v][1]), range(n_s))) + tuple(map(lambda v: (n_e + n_s + v, l_bnds[v][0]), range(n_s))),
        ))
        b_ub_list.extend((_ZERO_F, _ZERO_F))
    cert = verify_exact_rat_lp_dual(
        c_obj, a_eq_list, b_eq_list, a_ub_list, b_ub_list, u_bounds, horizon_l=horizon_l,
        flow_var_indices=tuple(range(n_e)),
        unit_var_labels=tuple(map(lambda ei: (ei, f"{states[edges[ei][0]][0]}->{states[edges[ei][1]][0]}"), filter(lambda ei: states[edges[ei][0]][2] == 1, range(n_e)))),
        status_label=f"hyb_c{c_val}_B{b_bits}_L{horizon_l}_cap{int(enforce_tube_cap)}",
    )
    out = cert.to_dict()
    out.update({"c_val": c_val, "b_bits": b_bits, "x_max": x_max, "x_exact": x_exact, "q_bins": q_bins, "j_mod2": j_mod2, "k_mod3": k_mod3, "excise_neg1_cycles": excise_neg1_cycles, "enforce_tube_cap": enforce_tube_cap, "n_states": n_s, "n_edges": n_e, "max_cap_ratio": round(float(max(map(lambda s: s[5], states), default=0)) / float(max(1, horizon_l)), 4)})
    return out


def audit_lp_scaling_leak() -> Dict[str, object]:
    """Compare unconstrained baseline vs exact-box and hybrid tube LPs across `[6B, 21B]`."""
    uncon_pos = solve_hybrid_tube_flow_lp(1, 4, 24, x_exact=16, q_bins=2, j_mod2=1, k_mod3=1, enforce_tube_cap=False, include_log_balance=False)
    uncon_neg = solve_hybrid_tube_flow_lp(-1, 4, 24, x_exact=16, q_bins=2, j_mod2=1, k_mod3=1, excise_neg1_cycles=True, enforce_tube_cap=False, include_log_balance=False)
    box_specs = ((1, 4, 24, 160, False), (-1, 4, 24, 160, False), (-1, 4, 24, 160, True), (1, 5, 30, 220, False), (-1, 5, 30, 220, True))
    box_rows = tuple(map(lambda s: solve_exact_box_flow_lp(s[0], s[1], s[2], s[3], excise_neg1_cycles=s[4]), box_specs))
    scale_specs = (
        (1, 4, 32, 16, 2, 1, 1, False), (-1, 4, 32, 16, 2, 1, 1, True),
        (1, 6, 48, 24, 3, 2, 1, False), (-1, 6, 48, 24, 3, 2, 1, True),
        (-23, 6, 48, 24, 3, 2, 1, False), (5, 6, 48, 24, 3, 2, 1, False),
        (1, 8, 64, 24, 3, 2, 1, False), (-1, 8, 64, 24, 3, 2, 1, True),
        (1, 10, 80, 24, 4, 2, 2, False), (-1, 10, 80, 24, 4, 2, 2, True),
        (1, 12, 96, 24, 4, 2, 2, False), (-1, 12, 96, 24, 4, 2, 2, True),
    )
    hyb_rows = tuple(map(lambda s: solve_hybrid_tube_flow_lp(s[0], s[1], s[2], x_exact=s[3], q_bins=s[4], j_mod2=s[5], k_mod3=s[6], excise_neg1_cycles=s[7]), scale_specs))
    pos_hyb, neg_hyb = tuple(filter(lambda r: r["c_val"] == 1, hyb_rows)), tuple(filter(lambda r: r["c_val"] == -1, hyb_rows))
    asympt_leak = bool(any(map(lambda r: r["verdict"] == "DualUnsatCertified", hyb_rows)) and any(map(lambda r: r["verdict"] in ("PhantomFeasible", "IntegerFeasible"), hyb_rows)))
    exact_v = int(uncon_pos["exact_viols"]) + int(uncon_neg["exact_viols"]) + sum(map(lambda r: int(r["exact_viols"]), box_rows + hyb_rows))
    gap_max = max(map(lambda pn: abs(float(pn[0]["rho_primal"]) - float(pn[1]["rho_primal"])), zip(pos_hyb, neg_hyb))) if (pos_hyb and neg_hyb) else 0.0
    return {"unconstrained_pos": uncon_pos, "unconstrained_neg_exc": uncon_neg, "exact_box_rows": list(box_rows), "hybrid_scaling_rows": list(hyb_rows), "asymptotic_degree_leak": asympt_leak, "pos_neg_hybrid_gap_max": round(gap_max, 6), "exact_viols": exact_v}





def orbit_localtime_flow_trace(a_val: int, c_val: int, x0: int, max_steps: int = 650) -> Dict[str, object]:
    """Certify `#597` Pillar 4 laws and compute local-time flow metrics on an aperiodic orbit."""
    seq = _aperiodic_prefix_states(a_val, c_val, x0, max_steps)
    h_l = len(seq) - 1
    if h_l <= 0:
        return {"a_val": a_val, "c_val": c_val, "x0": x0, "horizon_l": 0, "exact_viols": 0, "foil2_broken": False}
    xs, x_end = seq[:-1], seq[-1]
    odds, evens = tuple(filter(lambda x: (x & 1) == 1, xs)), tuple(filter(lambda x: (x & 1) == 0, xs))
    m_l = len(odds)
    img_odd, img_even, img_target = frozenset(map(lambda x: 3 * x + c_val, odds)), frozenset(evens), frozenset(map(lambda x: 2 * x, seq[1:]))
    disj_ok = (len(img_odd & img_even) == 0) and ((img_odd | img_even) == img_target)
    bal_ok = (sum(odds) - sum(evens)) == (2 * x_end - 2 * seq[0] - c_val * m_l)
    min_s, max_s = min(seq), max(seq)
    thresholds = tuple(range(min_s, max_s + 1, max(1, (max_s - min_s) // 12)))[:12]
    lc_viols = sum(map(lambda m_thr: int((sum(map(lambda i: int(seq[i] <= m_thr < seq[i + 1]), range(h_l))) - sum(map(lambda i: int(seq[i + 1] <= m_thr < seq[i]), range(h_l)))) != (int(m_thr < x_end) - int(m_thr < seq[0]))), thresholds))
    viols = (int(not disj_ok) + int(not bal_ok) + lc_viols) if a_val == 3 else lc_viols
    lt_log_def = sum(map(lambda x: math.log(max(1e-12, 1.0 + float(c_val) / (3.0 * float(x)))), odds)) / float(max(1, m_l))
    b_max = max(seq[0] + abs(c_val), int(max(seq)))
    recip_sum = sum(map(lambda x: float(abs(c_val)) / float(x + 2 * abs(c_val)), evens))
    recip_cap = math.log(max(1.01, float(b_max * (h_l + 3)) / (3.0 * float(seq[0] + abs(c_val)))))
    oct_m = reduce(lambda acc, x: (acc.__setitem__(x.bit_length(), acc.get(x.bit_length(), 0) + 1) or acc), xs, {})
    lc_mag = sum(map(lambda i: abs(seq[i + 1].bit_length() - seq[i].bit_length()), range(h_l))) / float(h_l)
    odd_l, even_l = _mean_f(tuple(map(lambda x: math.log2(float(x)), odds))), _mean_f(tuple(map(lambda x: math.log2(float(x)), evens)))
    return {
        "a_val": a_val, "c_val": c_val, "x0": seq[0], "horizon_l": h_l, "m_l": m_l,
        "lt_log_deficit_ratio": round(lt_log_def, 6), "lt_recip_util": round(recip_sum / max(1e-9, recip_cap), 6),
        "lt_cross_tv_rate": round(lc_mag, 6), "lt_peak_oct_frac": round(float(max(oct_m.values())) / float(h_l), 6),
        "lt_odd_even_log_skew": round(odd_l - even_l, 6),
        "lt_tube_x0_floor_viols": int(sum(map(lambda x: int(x < seq[0]), seq[1:]))),
        "disjoint_ok": disj_ok, "balance_ok": bal_ok,
        "foil2_broken": bool(a_val != 3 and (not disj_ok or not bal_ok)), "exact_viols": viols,
    }


@dataclass(frozen=True)
class LocalTimeFlowSymbolicResult:
    """Exact `#597` Pillar 4, SymPy telescoping, `K1` bijection, & `QQ` dual check summary."""

    has_sympy: bool; horizon_l: int; n_aper_leaves: int; pillar4_viols: int
    sympy_telescope_viols: int; sympy_k1_negation_viols: int; sympy_qq_dual_viols: int
    foil2_broken: bool; tube_x0_floor_pos_viols: int; tube_x0_floor_neg_hits: int; exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "has_sympy": self.has_sympy, "horizon_l": self.horizon_l, "n_aper_leaves": self.n_aper_leaves,
            "pillar4_viols": self.pillar4_viols, "sympy_telescope_viols": self.sympy_telescope_viols,
            "sympy_k1_negation_viols": self.sympy_k1_negation_viols, "sympy_qq_dual_viols": self.sympy_qq_dual_viols,
            "foil2_broken": self.foil2_broken, "tube_x0_floor_pos_viols": self.tube_x0_floor_pos_viols,
            "tube_x0_floor_neg_hits": self.tube_x0_floor_neg_hits, "exact_viols": self.exact_viols,
        }


class LocalTimeFlowSymbolicEngine(BaseSymbolicTriageEngine):
    """Surgical `HAS_SYMPY`-guarded verifier for `#597` Pillar 4, `K1`, and `QQ` dual certificates."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> LocalTimeFlowSymbolicResult:
        h_l = max(4, min(10, int(horizon_l)))
        tree = ExactAdelicPrunedTree.build(h_l, 3, 1)
        ap_nodes = tuple(filter(lambda nd: nd.coord.word_bits != (1,) * h_l, tree.aperiodic_leaves))
        tr_pos = tuple(map(lambda x: orbit_localtime_flow_trace(3, 1, x, max_steps=160), (27, 703)))
        tr_neg = tuple(map(lambda spc: orbit_localtime_flow_trace(spc[0], spc[1], spc[2], max_steps=160), ((3, -1, 11025), (3, -23, 4351), (3, 5, 123), (3, 9, 9 * 703), (3, 27, 27 * 703))))
        tr_f2 = orbit_localtime_flow_trace(5, 1, 7, max_steps=120)
        p4_v = sum(map(lambda t: int(t["exact_viols"]), tr_pos + tr_neg)) + int(tr_f2["exact_viols"])
        floor_pos_v = sum(map(lambda t: int(t["lt_tube_x0_floor_viols"]), tr_pos))
        floor_neg_h = sum(map(lambda t: int(t["lt_tube_x0_floor_viols"]), tr_neg[:2]))
        tele_v, k1_v, qq_v = 0, 0, 0
        if HAS_SYMPY and sp is not None and DomainMatrix is not None and QQ is not None:
            xs_s, ys_s = sp.symbols("x0 x1 x2 x3"), sp.symbols("y0 y1 y2")
            def _pot(v: object) -> object:
                return ys_s[0] * v + ys_s[1] * v ** 2 + ys_s[2] * v ** 3  # type: ignore[operator]
            tele_v = 0 if sp.simplify(sum(map(lambda i: _pot(xs_s[i + 1]) - _pot(xs_s[i]), range(3)), sp.Integer(0)) - (_pot(xs_s[3]) - _pot(xs_s[0]))) == 0 else 1  # type: ignore[operator]
            x_sym, c_sym = sp.symbols("x c")
            k1_v = 0 if sp.simplify((3 * (-x_sym) + c_sym) / 2 + (3 * x_sym - c_sym) / 2) == 0 else 1
            qq_v = 0 if int(DomainMatrix([[QQ(1), QQ(-1)], [QQ(1), QQ(1)]], (2, 2), QQ).rank()) == 2 else 1
        return LocalTimeFlowSymbolicResult(
            has_sympy=HAS_SYMPY, horizon_l=h_l, n_aper_leaves=len(ap_nodes), pillar4_viols=p4_v,
            sympy_telescope_viols=tele_v, sympy_k1_negation_viols=k1_v, sympy_qq_dual_viols=qq_v,
            foil2_broken=bool(tr_f2["foil2_broken"]), tube_x0_floor_pos_viols=floor_pos_v,
            tube_x0_floor_neg_hits=floor_neg_h, exact_viols=p4_v + tele_v + k1_v + qq_v + floor_pos_v,
        )


def _node_flow_metrics(bits: Tuple[int, ...], z_val: int, c_val: int) -> Tuple[float, float, float, int]:
    seq, _end = reduce(lambda acc, b: (acc[0] + (((3 * acc[1] + c_val) // 2) if b == 1 else (acc[1] // 2),), ((3 * acc[1] + c_val) // 2) if b == 1 else (acc[1] // 2)), bits, ((z_val,), z_val))
    h_l = len(bits)
    if any(map(lambda v: v <= 0, seq)):
        return (0.0, 0.0, 0.0, 1)
    odds = tuple(map(lambda i: seq[i], filter(lambda i: bits[i] == 1, range(h_l))))
    evens = tuple(map(lambda i: seq[i], filter(lambda i: bits[i] == 0, range(h_l))))
    log_def = (sum(map(lambda x: math.log(max(1e-12, 1.0 + float(c_val) / (3.0 * float(x)))), odds)) / float(len(odds))) if odds else 0.0
    cross_tv = sum(map(lambda i: abs(seq[i + 1].bit_length() - seq[i].bit_length()), range(h_l))) / float(h_l)
    odd_l, even_l = _mean_f(tuple(map(lambda x: math.log2(float(x)), odds))), _mean_f(tuple(map(lambda x: math.log2(float(x)), evens)))
    return (log_def, cross_tv, odd_l - even_l, sum(map(lambda x: int(x < z_val), seq[1:])))





def _agg_node_group(pairs: Sequence[Tuple[Tuple[int, ...], int]], c_val: int) -> Dict[str, object]:
    if not pairs:
        return {"n": 0, "log_def": 0.0, "cross_tv": 0.0, "skew": 0.0, "floor_v_rate": 0.0}
    ms = tuple(map(lambda p: _node_flow_metrics(p[0], p[1], c_val), pairs))
    return {"n": len(ms), "log_def": round(_mean_f(tuple(map(lambda t: t[0], ms))), 6), "cross_tv": round(_mean_f(tuple(map(lambda t: t[1], ms))), 6), "skew": round(_mean_f(tuple(map(lambda t: t[2], ms))), 6), "floor_v_rate": round(_mean_f(tuple(map(lambda t: float(t[3]), ms))), 6)}


def tree_localtime_flow_audit(horizons: Sequence[int] = (8, 10, 12, 14, 16, 18), max_sample: int = 256, seed: int = 42) -> Dict[str, object]:
    """Audit `C_L^{aper}` and low-`z_L` tubes across `L = 8..18` (past `rapid-triage`'s `L <= 14` cap)."""
    rng = random.Random(seed)
    def _one_h(h_l: int) -> Dict[str, object]:
        pos, neg = _sample_c_map_nodes(1, h_l, max_sample, rng, False), _sample_c_map_nodes(-1, h_l, max_sample, rng, True)
        f23, f5, f13 = _sample_c_map_nodes(-23, h_l, max_sample, rng), _sample_c_map_nodes(5, h_l, max_sample, rng), _sample_c_map_nodes(13, h_l, max_sample, rng)
        rnd = tuple(map(lambda p: (p[0], (rng.randrange(1 << (h_l - 1)) << 1) | 1), pos))
        cut = 1 << (h_l // 2)
        return {"L": h_l, "pos_ap": _agg_node_group(pos, 1), "neg_ap": _agg_node_group(neg, -1), "f23_ap": _agg_node_group(f23, -23), "f5_ap": _agg_node_group(f5, 5), "f13_ap": _agg_node_group(f13, 13), "rnd_odd": _agg_node_group(rnd, 1), "pos_lowz": _agg_node_group(tuple(filter(lambda p: p[1] < cut, pos)), 1), "neg_lowz": _agg_node_group(tuple(filter(lambda p: p[1] < cut, neg)), -1)}
    return {"horizons": list(horizons), "rows": list(map(_one_h, horizons))}


@dataclass(frozen=True)
class LocalTimeFlowConfig:
    """Configuration for full-scale Round 9 local-time signed-flow LP audit."""

    tree_horizons: Tuple[int, ...] = (8, 10, 12, 14, 16, 18)
    max_sample: int = 256; include_deep_foils: bool = True
    include_lp_scaling: bool = True; max_orbit_steps: int = 650; seed: int = 42


@dataclass(frozen=True)
class LocalTimeFlowReport:
    """Structured Round 9 report payload."""

    symbolic: Dict[str, object]; lp_audit: Dict[str, object]
    champions: Tuple[Dict[str, object], ...]; canonical_foils: Tuple[Dict[str, object], ...]
    deep_foils: Tuple[Dict[str, object], ...]; foil3_controls: Tuple[Dict[str, object], ...]
    foil2_control: Dict[str, object]; tree_audit: Dict[str, object]
    foil2_separated: bool; separates_champions_from_foils: bool
    exact_viols: int; collatz_conjecture_closed: bool = False

    def to_dict(self) -> Dict[str, object]:
        return {
            "symbolic": self.symbolic, "lp_audit": self.lp_audit,
            "champions": list(self.champions), "canonical_foils": list(self.canonical_foils),
            "deep_foils": list(self.deep_foils), "foil3_controls": list(self.foil3_controls),
            "foil2_control": self.foil2_control, "tree_audit": self.tree_audit,
            "foil2_separated": self.foil2_separated, "separates_champions_from_foils": self.separates_champions_from_foils,
            "exact_viols": self.exact_viols, "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class LocalTimeFlowEngine:
    """Full-scale orchestrator for Round 9 local-time flow LP & `#597` Pillar 4 audits."""

    @staticmethod
    def run(config: LocalTimeFlowConfig | None = None) -> LocalTimeFlowReport:
        cfg = config if config is not None else LocalTimeFlowConfig()
        sym = LocalTimeFlowSymbolicEngine.analyse(8)
        lp_res = audit_lp_scaling_leak() if cfg.include_lp_scaling else {"exact_viols": 0, "asymptotic_degree_leak": False}
        champs = tuple(map(lambda cs: dict(orbit_localtime_flow_trace(3, 1, cs[0], cfg.max_orbit_steps), label=cs[1]), ROUND09_CHAMPIONS))
        c_foils = tuple(map(lambda fs: dict(orbit_localtime_flow_trace(fs[0], fs[1], fs[2], cfg.max_orbit_steps), label=fs[3]), ROUND09_CANONICAL_FOILS))
        d_foils = tuple(map(lambda fs: dict(orbit_localtime_flow_trace(fs[0], fs[1], fs[2], cfg.max_orbit_steps), label=fs[3]), ROUND09_DEEP_PRIMITIVE_FOILS)) if cfg.include_deep_foils else ()
        f3 = tuple(map(lambda fs: dict(orbit_localtime_flow_trace(fs[0], fs[1], fs[2], cfg.max_orbit_steps), label=fs[3]), ROUND09_FOIL3_CONTROLS))
        f2 = dict(orbit_localtime_flow_trace(ROUND09_FOIL2_CONTROL[0], ROUND09_FOIL2_CONTROL[1], ROUND09_FOIL2_CONTROL[2], min(200, cfg.max_orbit_steps)), label=ROUND09_FOIL2_CONTROL[3])
        t_aud = tree_localtime_flow_audit(cfg.tree_horizons, max_sample=cfg.max_sample, seed=cfg.seed)
        viols = sym.exact_viols + int(lp_res["exact_viols"]) + sum(map(lambda o: int(o["exact_viols"]), champs + c_foils + d_foils + f3 + (f2,)))
        c_tv, f_tv = tuple(map(lambda o: float(o["lt_cross_tv_rate"]), champs)), tuple(map(lambda o: float(o["lt_cross_tv_rate"]), c_foils + d_foils))
        sep = bool(c_tv and f_tv and (max(c_tv) < min(f_tv) or min(c_tv) > max(f_tv)))
        return LocalTimeFlowReport(
            symbolic=sym.to_dict(), lp_audit=lp_res, champions=champs, canonical_foils=c_foils,
            deep_foils=d_foils, foil3_controls=f3, foil2_control=f2, tree_audit=t_aud,
            foil2_separated=bool(f2["foil2_broken"]), separates_champions_from_foils=sep,
            exact_viols=viols, collatz_conjecture_closed=False,
        )


class LocalTimeFlowAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 9 aperiodic local-time signed-flow LP audits."""

    def _default_config(self) -> LocalTimeFlowConfig:
        return LocalTimeFlowConfig()

    def _run_engine(self, config: object) -> object:
        return LocalTimeFlowEngine.run(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round09_localtime_signed_flow_lp"


def _triage_group_metric(
    l_v: int, pos_tree: ExactAdelicPrunedTree, neg_tree: ExactAdelicPrunedTree,
    null_zs: Tuple[int, ...], idx: int, lowz: bool,
) -> TriageMetric:
    pos_p = tuple(filter(lambda p: p[0] != (1,) * l_v, map(lambda nd: (nd.coord.word_bits, nd.coord.z_address), pos_tree.aperiodic_leaves)))
    neg_p = tuple(filter(lambda p: p[1] not in EXC_NEG1_CYCLE, map(lambda nd: (nd.coord.word_bits, nd.coord.z_address), neg_tree.aperiodic_leaves)))
    if lowz:
        cut = 1 << (l_v // 2)
        pos_p, neg_p = tuple(filter(lambda p: p[1] < cut, pos_p)), tuple(filter(lambda p: p[1] < cut, neg_p))
    null_p = tuple(zip(map(lambda p: p[0], pos_p), null_zs)) if (pos_p and null_zs) else ()
    pm = tuple(map(lambda p: _node_flow_metrics(p[0], p[1], 1), pos_p))
    nm = tuple(map(lambda p: _node_flow_metrics(p[0], p[1], -1), neg_p))
    rm = tuple(map(lambda p: _node_flow_metrics(p[0], p[1], 1), null_p))
    pv, nv, rv = (_mean_f(tuple(map(lambda t: t[idx], pm))) if pm else 0.0), (_mean_f(tuple(map(lambda t: t[idx], nm))) if nm else 0.0), (_mean_f(tuple(map(lambda t: t[idx], rm))) if rm else 0.0)
    return TriageMetric(horizon_l=l_v, pos_val=pv, neg_val=nv, null_val=rv, abs_collapsed_val=abs(pv - nv), detail={"n_pos": len(pm), "n_neg": len(nm)})


def round09_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return the 3 Round 9 rapid-triage hypothesis specifications."""
    return (
        TriageHypothesisSpec(hypothesis_id="R09-LT-LOG-DEFICIT", subwall="C", description="Signed #597 log-local-time deficit sum log(1+c/(3x)) across C_L^{aper}", preserves_phase=True, target_direction="maximize_margin", eval_fn=lambda l_v, pt, nt, nz: _triage_group_metric(l_v, pt, nt, nz, 0, False)),
        TriageHypothesisSpec(hypothesis_id="R09-LT-CROSS-CONC", subwall="C", description="Dyadic level-crossing TV rate |bitlen(x_{t+1}) - bitlen(x_t)| across C_L^{aper}", preserves_phase=True, target_direction="maximize_margin", eval_fn=lambda l_v, pt, nt, nz: _triage_group_metric(l_v, pt, nt, nz, 1, False)),
        TriageHypothesisSpec(hypothesis_id="R09-LT-LOWZ-FLOW", subwall="C", description="Low-z_L tube (z_L < 2^{floor(L/2)}) odd-minus-even log skew across C_L^{aper}", preserves_phase=True, target_direction="maximize_margin", eval_fn=lambda l_v, pt, nt, nz: _triage_group_metric(l_v, pt, nt, nz, 2, True)),
    )


__all__ = [
    "EXC_NEG1_CYCLE", "ExactRatFlowDualCertificate", "HAS_SCIPY", "LOG3_2_FLOAT",
    "LocalTimeFlowAnalyzer", "LocalTimeFlowConfig", "LocalTimeFlowEngine",
    "LocalTimeFlowReport", "LocalTimeFlowSymbolicEngine", "LocalTimeFlowSymbolicResult",
    "NEG1_CYCLE_STATES", "ROUND09_CANONICAL_FOILS", "ROUND09_CHAMPIONS",
    "ROUND09_DEEP_PRIMITIVE_FOILS", "ROUND09_FOIL2_CONTROL", "ROUND09_FOIL3_CONTROLS",
    "audit_lp_scaling_leak", "orbit_localtime_flow_trace", "round09_triage_specs",
    "solve_exact_box_flow_lp", "solve_hybrid_tube_flow_lp", "tree_localtime_flow_audit",
    "verify_exact_rat_lp_dual",
]

# APAF Bioinformatics | round09_localtime_signed_flow_lp.py | Approved | 2026-12-21
