"""Pure-functional primitives for Round 6 termination theory: MLRF/NRF, SCT, and Parikh VASS.

Strict engineering discipline: zero imperative loops (`for`/`while`), zero nested or
multi-clause comprehensions, Python `3.9.6`-safe, optional `scipy`/`sympy` guards.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain, groupby, product
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .base6_ca_srs_ops import SrsRule, build_collatz_base2_srs, build_collatz_base6_srs
from .bit_polytope_cuts_ops import exact_frac_farkas_verify, solve_polytope_lp_robust
from .domain_base import rref_rank_mod_or_frac
from .models import ShortcutMap

try:
    from scipy.optimize import linprog as _scipy_linprog  # type: ignore[import-not-found]
    HAS_SCIPY: bool = True
except ImportError:  # pragma: no cover
    _scipy_linprog = None  # type: ignore[assignment]
    HAS_SCIPY = False

try:
    from sympy.polys.domains import QQ as _sp_QQ  # type: ignore[import-not-found]
    from sympy.polys.matrices import DomainMatrix as _sp_DM  # type: ignore[import-not-found]
    HAS_SYMPY: bool = True
except ImportError:  # pragma: no cover
    _sp_QQ = _sp_DM = None  # type: ignore[assignment]
    HAS_SYMPY = False

HAS_NUMPY_SCIPY: bool = HAS_SCIPY
_ZERO_F: Fraction = Fraction(0, 1)
_ONE_F: Fraction = Fraction(1, 1)
SCT_NONE: int = 0
SCT_WEAK: int = 1
SCT_STRICT: int = 2
from .overnight_common import FloatRow, FracRow

_ScgMat = Tuple[int, ...]

__all__ = (
    "AffineTransitionEdge", "ConeTransition", "HAS_NUMPY_SCIPY", "HAS_SCIPY", "HAS_SYMPY",
    "SCT_NONE", "SCT_STRICT", "SCT_WEAK", "build_ackermann_and_swap_scg_controls",
    "build_bg_benchmark_loops", "build_cfg_cone_transitions", "build_collatz_scg_system",
    "build_kstep_residue_cfg", "build_residue_cfg", "build_srs_parikh_cone_transitions",
    "build_stratified_srs_vass", "compute_vass_parikh_invariants", "karp_max_cycle_mean_exact",
    "sct_compose", "sct_idempotent_closure", "solve_llrf_exact_frac",
    "solve_nrf_multiphase_exact_frac", "solve_unwrapped_parikh_separability_exact_frac",
    "solve_vass_t_semiflow_exact_frac", "v2_int", "verify_mod_m_graph_isomorphism",
)


@dataclass(frozen=True)
class AffineTransitionEdge:
    """Exact residue-stratified affine shortcut transition on `Z / M Z`."""

    src: int; dst: int; label: str; parity_word: Tuple[int, ...]; is_odd: bool
    a_pow: int; c_sum: int; den_pow: int; x_base: int; dx_ray: int
    x_next_base: int; dx_next_ray: int; u_delta: int; u_reset: bool; u_min: int
    kappa_carry: Fraction; log_drift: float


@dataclass(frozen=True)
class ConeTransition:
    """Exact translated-simplicial-cone transition `conv(vertices) + cone(rays)`."""

    src: int; dst: int; label: str
    vertices: Tuple[Tuple[Tuple[Fraction, ...], Tuple[Fraction, ...]], ...]
    rays: Tuple[Tuple[Tuple[Fraction, ...], Tuple[Fraction, ...]], ...]


def v2_int(n: int) -> int:
    """Return `2`-adic valuation `v_2(n)` for nonzero integer `n` (Python 3.9.6-safe)."""
    val = abs(int(n))
    if val == 0:
        raise ValueError("v2_int undefined at 0")
    low = val & -val
    return low.bit_length() - 1


def _ceil_div(num: int, den: int) -> int:
    return -((-num) // den) if num >= 0 else (num // den)


def _min_x_in_class(rem: int, step_mod: int, x_min: int, a_pow: int, c_sum: int, den_pow: int) -> int:
    t0 = max(0, _ceil_div(x_min - rem, step_mod))
    x0 = rem + t0 * step_mod
    num0 = a_pow * x0 + c_sum
    if num0 >= den_pow:
        return x0
    need = _ceil_div(den_pow - num0, a_pow * step_mod)
    return x0 + max(0, need) * step_mod


def _simulate_k_word(a_val: int, c_val: int, r_start: int, k_steps: int) -> Tuple[Tuple[int, ...], int, int]:
    """Return `(parity_word, a_pow, c_sum)` determined by `r_start mod 2^k_steps`."""
    def _step(st: Tuple[Tuple[int, ...], int, int, int], _i: int) -> Tuple[Tuple[int, ...], int, int, int]:
        w_acc, ap, cs, cur = st
        if (cur & 1) == 0:
            return (w_acc + (0,), ap, cs, cur // 2)
        return (w_acc + (1,), ap * a_val, cs * a_val + (1 << len(w_acc)) * c_val, (a_val * cur + c_val) // 2)

    w, ap, cs, _end = reduce(_step, range(k_steps), ((), 1, 0, r_start))
    return (w, ap, cs)


def _make_1step_edge(
    a_val: int, c_val: int, mod_m: int, x_min: int, r: int, b: int,
    run_src: int, cap_ones_run: int, n_runs: int,
) -> Optional[AffineTransitionEdge]:
    is_odd = (r & 1) == 1
    if is_odd and cap_ones_run > 0 and run_src >= cap_ones_run:
        return None
    half_m = mod_m // 2
    ap, cs, dp = (a_val, c_val, 2) if is_odd else (1, 0, 2)
    r_dst = (((a_val * r + c_val) // 2 if is_odd else (r // 2)) + b * half_m) % mod_m
    run_dst = (run_src + 1) if (is_odd and cap_ones_run > 0) else 0
    src_id = r * n_runs + run_src
    dst_id = r_dst * n_runs + run_dst
    step_mod = 2 * mod_m
    rem_b = b * mod_m + r
    xb = _min_x_in_class(rem_b, step_mod, x_min, ap, cs, dp)
    xnb = (ap * xb + cs) // dp
    kappa = Fraction(ap * r + cs - dp * r_dst, mod_m)
    dst_odd = (r_dst & 1) == 1
    if is_odd and a_val == 3:
        ud, ur, um = (-1, False, 2) if dst_odd else (0, True, 1)
    elif (not is_odd) and dst_odd:
        ud, ur, um = (0, True, 0)
    else:
        ud, ur, um = (0, False, 0) if (not is_odd) else (0, True, 0)
    slope = float(ap) / float(dp)
    lbl = f"r{r}_b{b}_{'1' if is_odd else '0'}" + (f"_s{run_src}" if cap_ones_run > 0 else "")
    return AffineTransitionEdge(
        src=src_id, dst=dst_id, label=lbl, parity_word=(1 if is_odd else 0,), is_odd=is_odd,
        a_pow=ap, c_sum=cs, den_pow=dp, x_base=xb, dx_ray=step_mod, x_next_base=xnb,
        dx_next_ray=ap * mod_m, u_delta=ud, u_reset=ur, u_min=um, kappa_carry=kappa,
        log_drift=math.log2(slope),
    )


def build_residue_cfg(
    a_val: int, c_val: int, mod_m: int, x_min: int = 2,
    cap_ones_run: int = 0, excise_states: Sequence[int] = (),
) -> Tuple[int, Tuple[AffineTransitionEdge, ...]]:
    """Build exact residue-stratified affine CFG `G_{a, c}(M)` for even `M >= 2`."""
    if mod_m < 2 or (mod_m & 1) == 1:
        raise ValueError(f"Expected even modulus M >= 2, got {mod_m}")
    n_runs = (cap_ones_run + 1) if cap_ones_run > 0 else 1
    exc = frozenset(excise_states)
    pairs = tuple(product(range(mod_m), (0, 1), range(n_runs)))
    raw = tuple(map(lambda t: _make_1step_edge(a_val, c_val, mod_m, x_min, t[0], t[1], t[2], cap_ones_run, n_runs), pairs))
    edges = tuple(filter(lambda e: e is not None and (e.src // n_runs) not in exc and (e.dst // n_runs) not in exc, raw))
    return (mod_m * n_runs, edges)  # type: ignore[return-value]


def _make_kstep_edge(
    a_val: int, c_val: int, mod_m: int, k_steps: int, x_min: int, r: int, b: int,
    run_src: int, cap_ones_run: int, n_runs: int,
) -> Optional[AffineTransitionEdge]:
    step_mod = mod_m << k_steps
    rem_b = b * mod_m + r
    w, ap, cs = _simulate_k_word(a_val, c_val, rem_b, k_steps)
    def _run_step(acc: Tuple[int, bool], bit: int) -> Tuple[int, bool]:
        cur, ok = acc
        if not ok:
            return acc
        if bit == 1:
            nxt = cur + 1
            return (nxt, nxt <= cap_ones_run)
        return (0, True)
    run_dst, run_ok = reduce(_run_step, w, (run_src, True)) if cap_ones_run > 0 else (0, True)
    if not run_ok:
        return None
    dp = 1 << k_steps
    r_dst = ((ap * rem_b + cs) // dp) % mod_m
    xb = _min_x_in_class(rem_b, step_mod, x_min, ap, cs, dp)
    xnb = (ap * xb + cs) // dp
    kappa = Fraction(ap * r + cs - dp * r_dst, mod_m)
    all_odd = all(map(lambda bit: bit == 1, w))
    all_even = all(map(lambda bit: bit == 0, w))
    if all_odd and a_val == 3:
        ud, ur, um = (-k_steps, False, k_steps)
    elif all_even and (r_dst & 1) == 0:
        ud, ur, um = (0, False, 0)
    else:
        ud, ur, um = (0, True, 0)
    lbl = f"r{r}_b{b}_" + "".join(map(str, w))
    return AffineTransitionEdge(
        src=r * n_runs + run_src, dst=r_dst * n_runs + run_dst, label=lbl,
        parity_word=w, is_odd=bool(w[0] == 1), a_pow=ap, c_sum=cs, den_pow=dp,
        x_base=xb, dx_ray=step_mod, x_next_base=xnb, dx_next_ray=ap * mod_m,
        u_delta=ud, u_reset=ur, u_min=um, kappa_carry=kappa, log_drift=math.log2(float(ap) / float(dp)),
    )


def build_kstep_residue_cfg(
    a_val: int, c_val: int, mod_m: int, k_steps: int, x_min: int = 2, cap_ones_run: int = 0,
) -> Tuple[int, Tuple[AffineTransitionEdge, ...]]:
    """Build exact deduplicated `K`-step compressed affine CFG over `Z / M Z`."""
    if k_steps <= 1:
        return build_residue_cfg(a_val, c_val, mod_m, x_min=x_min, cap_ones_run=cap_ones_run)
    n_runs = (cap_ones_run + 1) if cap_ones_run > 0 else 1
    b_max = 1 << k_steps
    triples = tuple(product(range(mod_m), range(b_max), range(n_runs)))
    raw = tuple(map(lambda t: _make_kstep_edge(a_val, c_val, mod_m, k_steps, x_min, t[0], t[1], t[2], cap_ones_run, n_runs), triples))
    kept = tuple(filter(lambda e: e is not None, raw))
    # Deduplicate identical `(src, dst, parity_word)` keeping smallest `x_base` (most general guard).
    sorted_e = sorted(kept, key=lambda e: (e.src, e.dst, e.parity_word, e.x_base))  # type: ignore[union-attr]
    dedup = tuple(map(lambda kv: next(kv[1]), groupby(sorted_e, key=lambda e: (e.src, e.dst, e.parity_word))))
    return (mod_m * n_runs, dedup)


def verify_mod_m_graph_isomorphism(mod_m: int, c_val: int, a_val: int = 3) -> Dict[str, object]:
    """Verify `K6`: `psi_c(r) = c * r mod M` maps `G_{3, +1}(M)` onto `G_{a, c}(M)`."""
    n1, e1 = build_residue_cfg(3, 1, mod_m, x_min=2)
    n2, e2 = build_residue_cfg(a_val, c_val, mod_m, x_min=2)
    sig1 = frozenset(map(lambda e: ((c_val * e.src) % mod_m, (c_val * e.dst) % mod_m, e.is_odd), e1))
    sig2 = frozenset(map(lambda e: (e.src, e.dst, e.is_odd), e2))
    sym_diff = len(sig1 ^ sig2)
    is_coprime = math.gcd(abs(c_val), 6) == 1
    return {
        "mod_m": mod_m, "a_val": a_val, "c_val": c_val, "n_locs": n1,
        "n_edges_ref": len(e1), "n_edges_cmp": len(e2), "coprime_to_6": is_coprime,
        "isomorphic": (n1 == n2 and sym_diff == 0), "symmetric_diff": sym_diff,
    }


def _edge_to_cone(e: AffineTransitionEdge, lift_u: bool, abs_c: int) -> ConeTransition:
    xb, dx = Fraction(e.x_base, 1), Fraction(e.dx_ray, 1)
    xnb, dxn = Fraction(e.x_next_base, 1), Fraction(e.dx_next_ray, 1)
    if not lift_u:
        return ConeTransition(e.src, e.dst, e.label, (((xb,), (xnb,)),), (((dx,), (dxn,)),))
    if e.is_odd and not e.u_reset:
        # Odd-to-odd (`a == 3`): `u = 2 + s`, `u' = 1 + s` (`s >= 0`).
        return ConeTransition(
            e.src, e.dst, e.label,
            (((xb, Fraction(2, 1)), (xnb, Fraction(1, 1))),),
            (((dx, _ZERO_F), (dxn, _ZERO_F)), ((_ZERO_F, _ONE_F), (_ZERO_F, _ONE_F))),
        )
    if e.is_odd and e.u_min == 1:
        # Odd-to-even (`a == 3`): `u = 1`, `u' = 0`.
        return ConeTransition(e.src, e.dst, e.label, (((xb, _ONE_F), (xnb, _ZERO_F)),), (((dx, _ZERO_F), (dxn, _ZERO_F)),))
    if (not e.is_odd) and e.u_reset:
        # Even-to-odd: `u = 0`, `1 <= u' <= x' + |c|` (exact convex hull of two translated cones).
        ub_hi = xnb + Fraction(abs_c, 1)
        return ConeTransition(
            e.src, e.dst, e.label,
            (((xb, _ZERO_F), (xnb, _ONE_F)), ((xb, _ZERO_F), (xnb, ub_hi))),
            (((dx, _ZERO_F), (dxn, _ZERO_F)), ((dx, _ZERO_F), (dxn, dxn))),
        )
    if e.is_odd:
        # Generic odd (`a != 3`): `u` arbitrary >= 0, `u'` arbitrary >= 0.
        return ConeTransition(
            e.src, e.dst, e.label,
            (((xb, _ZERO_F), (xnb, _ZERO_F)),),
            (((dx, _ZERO_F), (dxn, _ZERO_F)), ((_ZERO_F, _ONE_F), (_ZERO_F, _ZERO_F)), ((_ZERO_F, _ZERO_F), (_ZERO_F, _ONE_F))),
        )
    # Even-to-even: `u = 0`, `u' = 0`.
    return ConeTransition(e.src, e.dst, e.label, (((xb, _ZERO_F), (xnb, _ZERO_F)),), (((dx, _ZERO_F), (dxn, _ZERO_F)),))


def build_cfg_cone_transitions(
    edges: Sequence[AffineTransitionEdge], lift_u: bool = False, abs_c: int = 1,
) -> Tuple[ConeTransition, ...]:
    """Convert residue CFG edges into exact translated-simplicial-cone transitions."""
    return tuple(map(lambda e: _edge_to_cone(e, lift_u=lift_u, abs_c=abs_c), edges))


def build_bg_benchmark_loops() -> Tuple[Tuple[str, int, int, int, Tuple[ConeTransition, ...]], ...]:
    """Return canonical Ben-Amram & Genaim depth-2, -3, and -4 cascade loop positive controls."""
    def _u(n: int, i: int) -> Tuple[Fraction, ...]:
        return tuple(map(lambda j: _ONE_F if j == i else _ZERO_F, range(n)))
    def _neg(v: Tuple[Fraction, ...]) -> Tuple[Fraction, ...]:
        return tuple(map(lambda x: -x, v))
    z2, z3, z4 = (_ZERO_F,) * 2, (_ZERO_F,) * 3, (_ZERO_F,) * 4
    d2 = ConeTransition(0, 0, "bg_d2", ((z2, (_ZERO_F, -_ONE_F)),), ((_u(2, 0), _u(2, 0)), (_u(2, 1), (_ONE_F, _ONE_F)), (_neg(_u(2, 1)), (-_ONE_F, -_ONE_F))))
    d3 = ConeTransition(0, 0, "bg_d3", ((z3, (_ZERO_F, _ZERO_F, -_ONE_F)),), ((_u(3, 0), _u(3, 0)), (_u(3, 1), (_ONE_F, _ONE_F, _ZERO_F)), (_neg(_u(3, 1)), (-_ONE_F, -_ONE_F, _ZERO_F)), (_u(3, 2), (_ZERO_F, _ONE_F, _ONE_F)), (_neg(_u(3, 2)), (_ZERO_F, -_ONE_F, -_ONE_F))))
    d4 = ConeTransition(0, 0, "bg_d4", ((z4, (_ZERO_F, _ZERO_F, _ZERO_F, -_ONE_F)),), ((_u(4, 0), _u(4, 0)), (_u(4, 1), (_ONE_F, _ONE_F, _ZERO_F, _ZERO_F)), (_neg(_u(4, 1)), (-_ONE_F, -_ONE_F, _ZERO_F, _ZERO_F)), (_u(4, 2), (_ZERO_F, _ONE_F, _ONE_F, _ZERO_F)), (_neg(_u(4, 2)), (_ZERO_F, -_ONE_F, -_ONE_F, _ZERO_F)), (_u(4, 3), (_ZERO_F, _ZERO_F, _ONE_F, _ONE_F)), (_neg(_u(4, 3)), (_ZERO_F, _ZERO_F, -_ONE_F, -_ONE_F))))
    return (("bg_depth2", 1, 2, 2, (d2,)), ("bg_depth3", 1, 3, 3, (d3,)), ("bg_depth4", 1, 4, 4, (d4,)))


def _add_terms(acc: Dict[int, Fraction], pairs: Sequence[Tuple[int, Fraction]]) -> Dict[int, Fraction]:
    reduce(lambda _u, kv: acc.__setitem__(kv[0], acc.get(kv[0], _ZERO_F) + kv[1]), pairs, None)
    return dict(filter(lambda kv: kv[1] != _ZERO_F, acc.items()))


def _build_nrf_rows(
    transitions: Sequence[ConeTransition], n_locs: int, n_vars: int, depth: int, delta_offset: int,
) -> Tuple[List[FracRow], int]:
    """Build exact `Fraction` constraint rows `-LHS <= 0` for `NRF_d`."""
    stride = n_vars + 1
    def _c_idx(loc: int, ph: int, var_i: int) -> int:
        return ((loc * depth + ph) * stride) + var_i
    def _g_idx(loc: int, ph: int) -> int:
        return ((loc * depth + ph) * stride) + n_vars
    def _dec_row(tr: ConeTransition, ei: int, ph: int, x_v: Tuple[Fraction, ...], xn_v: Tuple[Fraction, ...], is_pt: bool) -> FracRow:
        acc: Dict[int, Fraction] = {}
        pairs_p = tuple(map(lambda j: (_c_idx(tr.src, ph, j), -x_v[j]), range(n_vars)))
        pairs_q = tuple(map(lambda j: (_c_idx(tr.dst, ph, j), xn_v[j]), range(n_vars)))
        pairs_prev = tuple(map(lambda j: (_c_idx(tr.src, ph - 1, j), -x_v[j]), range(n_vars))) if ph > 0 else ()
        _add_terms(acc, pairs_p)
        _add_terms(acc, pairs_q)
        _add_terms(acc, pairs_prev)
        if is_pt:
            _add_terms(acc, ((_g_idx(tr.src, ph), -_ONE_F), (_g_idx(tr.dst, ph), _ONE_F), (delta_offset + ei, _ONE_F)))
            if ph > 0:
                _add_terms(acc, ((_g_idx(tr.src, ph - 1), -_ONE_F),))
        return (dict(filter(lambda kv: kv[1] != _ZERO_F, acc.items())), _ZERO_F)
    def _nn_row(loc: int, x_v: Tuple[Fraction, ...], is_pt: bool) -> FracRow:
        acc: Dict[int, Fraction] = {}
        _add_terms(acc, tuple(map(lambda j: (_c_idx(loc, depth - 1, j), -x_v[j]), range(n_vars))))
        if is_pt:
            _add_terms(acc, ((_g_idx(loc, depth - 1), -_ONE_F),))
        return (dict(filter(lambda kv: kv[1] != _ZERO_F, acc.items())), _ZERO_F)
    def _rows_for_edge(ie: Tuple[int, ConeTransition]) -> Tuple[FracRow, ...]:
        ei, tr = ie
        pts_dec = tuple(chain.from_iterable(map(lambda ph: tuple(map(lambda vx: _dec_row(tr, ei, ph, vx[0], vx[1], True), tr.vertices)), range(depth))))
        ray_dec = tuple(chain.from_iterable(map(lambda ph: tuple(map(lambda rx: _dec_row(tr, ei, ph, rx[0], rx[1], False), tr.rays)), range(depth))))
        pts_nn = tuple(map(lambda vx: _nn_row(tr.src, vx[0], True), tr.vertices))
        ray_nn = tuple(map(lambda rx: _nn_row(tr.src, rx[0], False), tr.rays))
        return pts_dec + ray_dec + pts_nn + ray_nn
    return (list(chain.from_iterable(map(_rows_for_edge, enumerate(transitions)))), n_locs * depth * stride)


def _eval_frac_row_lhs(row: FracRow, vals: Sequence[Fraction]) -> Fraction:
    return sum(map(lambda kv: kv[1] * vals[kv[0]], row[0].items()), _ZERO_F)


def _to_float_row(row: FracRow) -> FloatRow:
    return (list(map(lambda kv: (kv[0], float(kv[1])), sorted(row[0].items()))), float(row[1]))


def _extract_unbounded_nrf_farkas(
    ub_frac: Sequence[FracRow], n_f: int, n_edges: int, max_denom: int = 10 ** 6,
) -> Tuple[bool, str, Tuple[str, ...]]:
    """Prove global `NRF_d` impossibility for ALL `(c, gamma) in R^{n_f}` via exact Farkas."""
    if not HAS_SCIPY or _scipy_linprog is None:
        return (False, "scipy_unavailable", ())
    n_tot = n_f + n_edges
    # Feasibility cone: `A_ub * [f, delta] <= 0`, `-sum(delta) <= -1`, `f free`, `delta >= 0`.
    sum_row: FracRow = (dict(map(lambda ei: (n_f + ei, -_ONE_F), range(n_edges))), -_ONE_F)
    all_ub = list(ub_frac) + [sum_row]
    lb = [-1e9] * n_f + [0.0] * n_edges
    ub_b = [1e9] * n_f + [1e9] * n_edges
    # Solve direct dual Farkas feasibility: `y >= 0`, `A_ub^T y = 0` on `f`, `A_ub^T y >= 0` on `delta`, `b^T y < 0`.
    n_r = len(all_ub)
    eq_rows = tuple(map(lambda j: (list(filter(lambda iv: iv[1] != 0.0, map(lambda ri: (ri, float(all_ub[ri][0].get(j, _ZERO_F))), range(n_r)))), 0.0), range(n_f)))
    d_rows = tuple(map(lambda ei: (list(filter(lambda iv: iv[1] != 0.0, map(lambda ri: (ri, float(-all_ub[ri][0].get(n_f + ei, _ZERO_F))), range(n_r)))), 0.0), range(n_edges)))
    # Normalise `y[n_r - 1] = 1.0` so `b^T y = -1.0 < 0`.
    fix_lb = [0.0] * (n_r - 1) + [1.0]
    fix_ub = [1e6] * (n_r - 1) + [1.0]
    st, x_sol, _obj, _res = solve_polytope_lp_robust(eq_rows, d_rows, n_r, [1.0] * n_r, fix_lb, fix_ub)
    if st != "OPTIMAL" or x_sol is None:
        return (False, f"farkas_dual_{st}", ())
    # Exact check: all rows `all_ub` have `b_i = 0` except last (`b = -1`); verify `y >= 0`, `(A^T y)_f == 0`, `(A^T y)_delta >= 0`.
    y_frac = tuple(map(lambda v: Fraction(int(round(v))) if abs(v - round(v)) < 1e-12 else Fraction(v).limit_denominator(max_denom), x_sol))
    y_pos = all(map(lambda v: v >= _ZERO_F, y_frac))
    def _col_sum(col: int) -> Fraction:
        return sum(map(lambda ri: y_frac[ri] * all_ub[ri][0].get(col, _ZERO_F), range(n_r)), _ZERO_F)
    f_zero = all(map(lambda j: _col_sum(j) == _ZERO_F, range(n_f)))
    d_nn = all(map(lambda ei: _col_sum(n_f + ei) >= _ZERO_F, range(n_edges)))
    b_neg = y_frac[-1] > _ZERO_F
    if y_pos and f_zero and d_nn and b_neg:
        nz = tuple(map(lambda i: f"r{i}:{y_frac[i]}", filter(lambda i: y_frac[i] > _ZERO_F, range(n_r))))[:6]
        return (True, "EXACT_UNBOUNDED_FARKAS_OK", nz)
    # Fallback to `exact_frac_farkas_verify` helper check for diagnostics.
    _ok, _msg = exact_frac_farkas_verify((), all_ub, n_tot, lb, ub_b, (), x_sol, max_denom=max_denom)
    return (False, f"farkas_resid(f0={f_zero},dn={d_nn},yp={y_pos},bn={b_neg})", ())


def solve_nrf_multiphase_exact_frac(
    transitions: Sequence[ConeTransition], n_locs: int, n_vars: int,
    depth: int, coeff_cap: float = 200.0, max_denom: int = 10 ** 6,
) -> Dict[str, object]:
    """Solve exact Ben-Amram & Genaim depth-`d` `NRF_d` LP with exact `Fraction` primal/Farkas certification."""
    n_edges = len(transitions)
    if n_edges == 0:
        return {"status": "VACUOUS_EMPTY", "depth": depth, "n_edges": 0, "n_ranked": 0, "exact_viols": 0, "farkas_certified": False}
    if not HAS_SCIPY:
        return {"status": "SCIPY_MISSING", "depth": depth, "n_edges": n_edges, "n_ranked": 0, "exact_viols": 0, "farkas_certified": False}
    ub_frac, n_f = _build_nrf_rows(transitions, n_locs, n_vars, depth, delta_offset=n_locs * depth * (n_vars + 1))
    n_tot = n_f + n_edges
    ub_flt = list(map(_to_float_row, ub_frac))
    c_vec = [0.0] * n_f + [-1.0] * n_edges
    lb = [-coeff_cap] * n_f + [0.0] * n_edges
    ub_b = [coeff_cap] * n_f + [1.0] * n_edges
    st, x_sol, opt_val, _res = solve_polytope_lp_robust((), ub_flt, n_tot, c_vec, lb, ub_b)
    if st != "OPTIMAL" or x_sol is None:
        return {"status": f"LP_{st}", "depth": depth, "n_edges": n_edges, "n_ranked": 0, "exact_viols": 1, "farkas_certified": False}
    n_ranked_flt = sum(map(lambda ei: 1 if x_sol[n_f + ei] > 0.5 else 0, range(n_edges)))
    if n_ranked_flt == 0 or (-opt_val) < 1e-6:
        fk_ok, fk_msg, fk_supp = _extract_unbounded_nrf_farkas(ub_frac, n_f, n_edges, max_denom=max_denom)
        return {
            "status": "UNSAT_FARKAS_CERTIFIED" if fk_ok else "UNSAT_FARKAS_UNVERIFIED",
            "depth": depth, "n_edges": n_edges, "n_ranked": 0, "ranked_frac": 0.0,
            "residual_edges": tuple(range(n_edges)), "exact_viols": 0 if fk_ok else 1,
            "farkas_certified": fk_ok, "farkas_note": fk_msg, "farkas_support": fk_supp,
        }
    f_frac = tuple(map(lambda v: Fraction(int(round(v))) if abs(v - round(v)) < 1e-10 else Fraction(v).limit_denominator(max_denom), x_sol[:n_f]))
    d_frac = tuple(map(lambda v: _ONE_F if v > 0.5 else _ZERO_F, x_sol[n_f:]))
    # Re-scale `f_frac` upwards if needed by minor rounding slack? No: check exact zero tolerance directly.
    full_vec = f_frac + d_frac
    viols = sum(map(lambda r: 0 if _eval_frac_row_lhs(r, full_vec) <= _ZERO_F else 1, ub_frac))
    if viols > 0:
        # Retry with exact integer-friendly scaled rounding (10^4 scale).
        sc = 10000
        f_sc = tuple(map(lambda v: Fraction(int(round(v * sc)), sc), x_sol[:n_f]))
        viols = sum(map(lambda r: 0 if _eval_frac_row_lhs(r, f_sc + d_frac) <= _ZERO_F else 1, ub_frac))
    ranked_idx = tuple(filter(lambda ei: d_frac[ei] > _ZERO_F, range(n_edges)))
    resid_idx = tuple(filter(lambda ei: d_frac[ei] == _ZERO_F, range(n_edges)))
    status = "FULL_NRF_CERTIFIED" if len(ranked_idx) == n_edges else "PARTIAL_NRF_CERTIFIED"
    return {
        "status": status if viols == 0 else "PRIMAL_ROUNDING_FAIL",
        "depth": depth, "n_edges": n_edges, "n_ranked": len(ranked_idx),
        "ranked_frac": round(float(len(ranked_idx)) / float(n_edges), 6),
        "residual_edges": resid_idx, "exact_viols": viols, "farkas_certified": False,
    }


def solve_llrf_exact_frac(
    transitions: Sequence[ConeTransition], n_locs: int, n_vars: int, max_depth: int = 4,
) -> Dict[str, object]:
    """Exact greedy ADFG/BG lexicographic LRF (`LLRF_d`) with exact `Fraction` Farkas on residual core."""
    def _peel(st: Tuple[Tuple[ConeTransition, ...], Tuple[int, ...], Dict[str, object]], _d: int) -> Tuple[Tuple[ConeTransition, ...], Tuple[int, ...], Dict[str, object]]:
        rem, counts, last = st
        if not rem:
            return st
        res = solve_nrf_multiphase_exact_frac(rem, n_locs, n_vars, depth=1)
        nr = int(res["n_ranked"])  # type: ignore[arg-type]
        if nr == 0:
            return (rem, counts + (0,), res)
        resid_idx = tuple(res.get("residual_edges", ()))  # type: ignore[arg-type]
        nxt_rem = tuple(map(lambda i: rem[i], resid_idx))
        return (nxt_rem, counts + (nr,), res)
    rem_f, per_rnd, last_res = reduce(_peel, range(max_depth), (tuple(transitions), (), {}))
    n_tot = len(transitions)
    n_rk = n_tot - len(rem_f)
    return {
        "status": "FULL_LLRF_CERTIFIED" if len(rem_f) == 0 else ("PARTIAL_LLRF_RESIDUAL" if n_rk > 0 else str(last_res.get("status", "UNSAT"))),
        "n_edges": n_tot, "n_ranked": n_rk, "ranked_frac": round(float(n_rk) / float(n_tot), 6) if n_tot else 1.0,
        "n_residual": len(rem_f), "ranked_per_round": per_rnd,
        "residual_farkas_certified": bool(last_res.get("farkas_certified", False)) if rem_f else True,
        "exact_viols": int(last_res.get("exact_viols", 0)) if last_res else 0,
    }


def sct_compose(g1: _ScgMat, g2: _ScgMat, n_params: int) -> _ScgMat:
    """Exact associative composition `g1 ; g2` of `n x n` size-change graphs over `{0, 1, 2}`."""
    def _cell(idx: int) -> int:
        i, j = divmod(idx, n_params)
        def _path(k: int) -> int:
            a, b = g1[i * n_params + k], g2[k * n_params + j]
            if a == 0 or b == 0:
                return 0
            return 2 if (a == 2 or b == 2) else 1
        return max(map(_path, range(n_params)))
    return tuple(map(_cell, range(n_params * n_params)))


def sct_idempotent_closure(
    edges: Sequence[Tuple[int, int, _ScgMat, str]], n_params: int,
    max_iters: int = 96, max_graphs: int = 80000,
) -> Dict[str, object]:
    """Exact Lee-Jones-Ben-Amram SCT semigroup closure with shortest witness-word tracking."""
    if not edges:
        return {"closed": True, "sct_holds": True, "n_closed_graphs": 0, "n_idempotents": 0, "n_failing_idempotents": 0, "failing_states_count": 0, "failing_state_frac": 0.0, "min_failing_cycle_len": 0, "sample_failing_witness": None}
    nodes = sorted(set(chain.from_iterable(map(lambda e: (e[0], e[1]), edges))))
    init_map: Dict[Tuple[int, int, _ScgMat], Tuple[int, str]] = {}
    reduce(lambda _u, e: init_map.__setitem__((e[0], e[1], e[2]), (1, e[3])) if ((e[0], e[1], e[2]) not in init_map) else None, edges, None)
    by_src: Dict[int, Tuple[Tuple[int, _ScgMat, str], ...]] = dict(
        map(lambda kv: (kv[0], tuple(map(lambda e: (e[1], e[2], e[3]), kv[1]))), groupby(sorted(edges, key=lambda e: e[0]), key=lambda e: e[0]))
    )

    def _step(st: Tuple[Dict[Tuple[int, int, _ScgMat], Tuple[int, str]], bool, bool], _i: int) -> Tuple[Dict[Tuple[int, int, _ScgMat], Tuple[int, str]], bool, bool]:
        cur, done, hit_cap = st
        if done or hit_cap:
            return st
        def _expand_item(item: Tuple[Tuple[int, int, _ScgMat], Tuple[int, str]]) -> Tuple[Tuple[Tuple[int, int, _ScgMat], Tuple[int, str]], ...]:
            (s, d, g), (ln, wd) = item
            outs = by_src.get(d, ())
            return tuple(map(lambda o: ((s, o[0], sct_compose(g, o[1], n_params)), (ln + 1, f"{wd}|{o[2]}")), outs))
        nxt_items = tuple(chain.from_iterable(map(_expand_item, cur.items())))
        added_box: List[int] = [0]
        def _merge(_u: None, kv: Tuple[Tuple[int, int, _ScgMat], Tuple[int, str]]) -> None:
            k, v = kv
            if k not in cur:
                if len(cur) >= max_graphs:
                    return None
                cur[k] = v
                added_box[0] += 1
            elif v[0] < cur[k][0]:
                cur[k] = v
            return None
        reduce(_merge, nxt_items, None)
        return (cur, added_box[0] == 0, len(cur) >= max_graphs and added_box[0] > 0)

    closed_map, is_closed, _capped = reduce(_step, range(max_iters), (init_map, False, False))
    idems = tuple(filter(lambda item: item[0][0] == item[0][1] and sct_compose(item[0][2], item[0][2], n_params) == item[0][2], closed_map.items()))
    failing = tuple(filter(lambda item: all(map(lambda p: item[0][2][p * n_params + p] != SCT_STRICT, range(n_params))), idems))
    fail_states = sorted(set(map(lambda item: item[0][0], failing)))
    best_fail = min(failing, key=lambda item: (item[1][0], item[0][0])) if failing else None
    return {
        "closed": is_closed, "sct_holds": is_closed and len(failing) == 0,
        "n_closed_graphs": len(closed_map), "n_idempotents": len(idems),
        "n_failing_idempotents": len(failing), "failing_states_count": len(fail_states),
        "failing_state_frac": round(float(len(fail_states)) / float(max(1, len(nodes))), 6),
        "min_failing_cycle_len": best_fail[1][0] if best_fail else 0,
        "sample_failing_witness": {"state": best_fail[0][0], "diag": tuple(map(lambda p: best_fail[0][2][p * n_params + p], range(n_params))), "word": best_fail[1][1]} if best_fail else None,
    }


def build_ackermann_and_swap_scg_controls() -> Dict[str, Dict[str, object]]:
    """Return exact positive controls for Ackermann 2-parameter SCT and swap-loop SCT."""
    ack = ((0, 0, (2, 0, 0, 0), "m-1"), (0, 0, (1, 0, 0, 2), "n-1"), (0, 0, (2, 0, 0, 0), "rec"))
    swap = ((0, 0, (0, 2, 1, 0), "swap"),)
    return {"ackermann": sct_idempotent_closure(ack, 2), "swap_loop": sct_idempotent_closure(swap, 2)}


def build_collatz_scg_system(
    cfg_edges: Sequence[AffineTransitionEdge], a_val: int, c_val: int, x_min: int, verify_max_x: int = 2000,
) -> Tuple[Tuple[Tuple[int, int, _ScgMat, str], ...], int]:
    """Build sound 3-parameter `(x, u = v_2(x + c), b_2 = bit_length(x))` SCGs and verify soundness."""
    def _arc_x(e: AffineTransitionEdge) -> int:
        lh, rh = e.a_pow * e.x_base + e.c_sum, e.den_pow * e.x_base
        if e.a_pow < e.den_pow and lh < rh:
            return SCT_STRICT
        if (e.a_pow < e.den_pow and lh <= rh) or (e.a_pow == e.den_pow and e.c_sum <= 0):
            return SCT_WEAK
        return SCT_NONE
    def _arc_u(e: AffineTransitionEdge) -> int:
        if a_val == 3 and (not e.u_reset):
            return SCT_STRICT if e.u_delta < 0 else (SCT_WEAK if e.u_delta == 0 else SCT_NONE)
        return SCT_NONE
    def _arc_b2(e: AffineTransitionEdge, x_arc: int) -> int:
        if (e.a_pow == 1 and e.c_sum == 0 and e.den_pow >= 2) or (2 * e.a_pow <= e.den_pow and 2 * (e.a_pow * e.x_base + e.c_sum) <= e.den_pow * e.x_base):
            return SCT_STRICT
        return SCT_WEAK if x_arc in (SCT_WEAK, SCT_STRICT) else SCT_NONE
    def _edge_scg(e: AffineTransitionEdge) -> Tuple[int, int, _ScgMat, str]:
        xa = _arc_x(e)
        ua = _arc_u(e)
        ba = _arc_b2(e, xa)
        lbl = "".join(map(str, e.parity_word))
        return (e.src, e.dst, (xa, 0, 0, 0, ua, 0, 0, 0, ba), lbl)
    scgs = tuple(map(_edge_scg, cfg_edges))
    # Empirical soundness audit over concrete integers in every edge's residue class.
    def _chk_edge(pair: Tuple[AffineTransitionEdge, Tuple[int, int, _ScgMat, str]]) -> int:
        e, (_s, _d, g, _l) = pair
        xa, ua, ba = g[0], g[4], g[8]
        if xa == 0 and ua == 0 and ba == 0:
            return 0
        n_samp = max(1, min(6, (verify_max_x // max(1, e.dx_ray)) + 1))
        def _chk_t(t: int) -> int:
            xv = e.x_base + t * e.dx_ray
            xnv = (e.a_pow * xv + e.c_sum) // e.den_pow
            v1 = 1 if (xa == 2 and not (xnv < xv)) or (xa == 1 and not (xnv <= xv)) else 0
            v3 = 1 if (ba == 2 and not (xnv.bit_length() < xv.bit_length())) or (ba == 1 and not (xnv.bit_length() <= xv.bit_length())) else 0
            v2 = 0
            if ua > 0 and (xv + c_val) != 0 and (xnv + c_val) != 0:
                u1, u2 = v2_int(xv + c_val), v2_int(xnv + c_val)
                v2 = 1 if (ua == 2 and not (u2 < u1)) or (ua == 1 and not (u2 <= u1)) else 0
            return v1 + v2 + v3
        return sum(map(_chk_t, range(n_samp)))
    s_viols = sum(map(_chk_edge, zip(cfg_edges, scgs)))
    return (scgs, s_viols)


def karp_max_cycle_mean_exact(edges: Sequence[AffineTransitionEdge], n_locs: int) -> float:
    """Compute exact Karp maximum cycle mean of `log_drift` over all reachable SCCs."""
    if not edges or n_locs == 0:
        return 0.0
    neg_inf = -1e18
    def _dp_step(dp_all: Tuple[Tuple[float, ...], ...], _k: int) -> Tuple[Tuple[float, ...], ...]:
        prev = dp_all[-1]
        buf: List[float] = [neg_inf] * n_locs
        def _rel(_u: None, e: AffineTransitionEdge) -> None:
            cand = prev[e.src] + e.log_drift
            if prev[e.src] > neg_inf * 0.5 and cand > buf[e.dst]:
                buf[e.dst] = cand
            return None
        reduce(_rel, edges, None)
        return dp_all + (tuple(buf),)
    init = (0.0,) * n_locs
    dp = reduce(_dp_step, range(n_locs), (init,))
    def _node_val(v: int) -> float:
        dn = dp[n_locs][v]
        if dn <= neg_inf * 0.5:
            return neg_inf
        ratios = tuple(map(lambda k: (dn - dp[k][v]) / float(n_locs - k), filter(lambda k: dp[k][v] > neg_inf * 0.5, range(n_locs))))
        return min(ratios) if ratios else neg_inf
    best = max(map(_node_val, range(n_locs)))
    return round(0.0 if best <= neg_inf * 0.5 else best, 6)


def _matrix_rank_qq(rows: Sequence[Tuple[int, ...]], n_cols: int) -> int:
    if not rows or n_cols == 0:
        return 0
    if HAS_SYMPY and _sp_DM is not None and _sp_QQ is not None:
        dm = _sp_DM(list(map(lambda r: list(map(lambda v: _sp_QQ(v), r)), rows)), (len(rows), n_cols), _sp_QQ)
        return int(dm.rank())
    rk, _p, _d = rref_rank_mod_or_frac(tuple(rows), n_cols, mod_p=None)
    return int(rk)


def compute_vass_parikh_invariants(
    n_locs: int, edges_src_dst: Sequence[Tuple[int, int]], counter_deltas: Sequence[Tuple[int, ...]],
) -> Dict[str, int]:
    """Compute exact `QQ` Kirchhoff cycle-space, P-invariant, and joint T-invariant dimensions."""
    n_edges = len(edges_src_dst)
    n_cnt = len(counter_deltas[0]) if counter_deltas else 0
    b_rows = tuple(map(lambda v: tuple(map(lambda e: (1 if e[1] == v else 0) - (1 if e[0] == v else 0), edges_src_dst)), range(n_locs)))
    c_rows = tuple(map(lambda j: tuple(map(lambda d: d[j], counter_deltas)), range(n_cnt)))
    rk_b = _matrix_rank_qq(b_rows, n_edges)
    rk_c = _matrix_rank_qq(c_rows, n_edges)
    rk_bc = _matrix_rank_qq(b_rows + c_rows, n_edges)
    return {
        "n_locs": n_locs, "n_edges": n_edges, "n_counters": n_cnt,
        "rank_kirchhoff": rk_b, "cycle_space_dim": n_edges - rk_b,
        "rank_counter": rk_c, "p_invariant_dim": n_cnt - rk_c,
        "joint_t_invariant_dim": n_edges - rk_bc,
    }


def _certify_box_farkas(
    eq_frac: Sequence[FracRow], ub_frac: Sequence[FracRow], n_vars: int, u_hi: float, max_denom: int,
) -> Tuple[bool, str]:
    ne, nu = len(eq_frac), len(ub_frac)
    eq_f = list(map(lambda ir: (_to_float_row(ir[1])[0] + [(n_vars + ir[0], -1.0), (n_vars + ne + ir[0], 1.0)], float(ir[1][1])), enumerate(eq_frac)))
    ub_f = list(map(lambda ir: (_to_float_row(ir[1])[0] + [(n_vars + 2 * ne + ir[0], -1.0)], float(ir[1][1])), enumerate(ub_frac)))
    n_s = 2 * ne + nu
    st, _x, obj, res = solve_polytope_lp_robust(eq_f, ub_f, n_vars + n_s, [0.0] * n_vars + [1.0] * n_s, [0.0] * (n_vars + n_s), [u_hi] * n_vars + [1e9] * n_s)
    if st != "OPTIMAL" or obj <= 1e-10 or res is None:
        return (False, f"phase1_{st}")
    lr = tuple(map(lambda v: -float(v), res.eqlin.marginals)) if (ne > 0 and getattr(res.eqlin, "marginals", None) is not None) else ()
    mr = tuple(map(lambda v: -float(v), res.ineqlin.marginals)) if (nu > 0 and getattr(res.ineqlin, "marginals", None) is not None) else ()
    ok1, gp1 = exact_frac_farkas_verify(eq_frac, ub_frac, n_vars, [0.0] * n_vars, [u_hi] * n_vars, lr, mr, max_denom=max_denom)
    return (True, gp1) if ok1 else exact_frac_farkas_verify(eq_frac, ub_frac, n_vars, [0.0] * n_vars, [u_hi] * n_vars, tuple(map(lambda v: -v, lr)), tuple(map(lambda v: max(0.0, -v), mr)), max_denom=max_denom)


def solve_vass_t_semiflow_exact_frac(
    n_locs: int, edges_src_dst: Sequence[Tuple[int, int]], counter_deltas: Sequence[Tuple[int, ...]],
    extra_ub_rows: Sequence[FracRow] = (), extra_eq_rows: Sequence[FracRow] = (), max_denom: int = 10 ** 6,
) -> Dict[str, object]:
    """Test existence of `y >= 0, sum y = 1, B y = 0, C y >= 0` with exact `Fraction` primal/Farkas cert."""
    n_e, n_c = len(edges_src_dst), (len(counter_deltas[0]) if counter_deltas else 0)
    if n_e == 0:
        return {"status": "EMPTY", "exact_viols": 0}
    if not HAS_SCIPY:
        return {"status": "SCIPY_MISSING", "exact_viols": 0}
    eq_b: Tuple[FracRow, ...] = tuple(map(lambda v: (dict(filter(lambda kv: kv[1] != _ZERO_F, map(lambda ei: (ei, Fraction((1 if edges_src_dst[ei][1] == v else 0) - (1 if edges_src_dst[ei][0] == v else 0), 1)), range(n_e)))), _ZERO_F), range(n_locs)))
    eq_frac = tuple(filter(lambda r: bool(r[0]), eq_b)) + ((dict(map(lambda ei: (ei, _ONE_F), range(n_e))), _ONE_F),) + tuple(extra_eq_rows)
    ub_c: Tuple[FracRow, ...] = tuple(map(lambda j: (dict(filter(lambda kv: kv[1] != _ZERO_F, map(lambda ei: (ei, Fraction(-counter_deltas[ei][j], 1)), range(n_e)))), _ZERO_F), range(n_c)))
    ub_frac = tuple(filter(lambda r: bool(r[0]), ub_c)) + tuple(extra_ub_rows)
    st, x_sol, _obj, _res = solve_polytope_lp_robust(list(map(_to_float_row, eq_frac)), list(map(_to_float_row, ub_frac)), n_e, list(map(lambda i: float(i + 1), range(n_e))), [0.0] * n_e, [1.0] * n_e)
    if st == "OPTIMAL" and x_sol is not None:
        yf = tuple(map(lambda v: Fraction(int(round(v))) if abs(v - round(v)) < 1e-12 else Fraction(max(0.0, v)).limit_denominator(max_denom), x_sol))
        s_y = sum(yf, _ZERO_F)
        yf = tuple(map(lambda v: v / s_y, yf)) if s_y > _ZERO_F else yf
        eq_v = sum(map(lambda r: 0 if _eval_frac_row_lhs(r, yf) == r[1] else 1, eq_frac))
        ub_v = sum(map(lambda r: 0 if _eval_frac_row_lhs(r, yf) <= r[1] else 1, ub_frac))
        return {"status": "T_SEMIFLOW_CERTIFIED" if (eq_v + ub_v == 0) else "T_SEMIFLOW_APPROX", "n_support": sum(map(lambda v: 1 if v > _ZERO_F else 0, yf)), "exact_viols": 0 if (eq_v + ub_v == 0) else 1, "primal_exact_ok": (eq_v + ub_v == 0), "farkas_certified": False}
    if st == "INFEASIBLE":
        fk_ok, fk_msg = _certify_box_farkas(eq_frac, ub_frac, n_e, 1.0, max_denom)
        return {"status": "NO_T_SEMIFLOW_FARKAS_CERTIFIED" if fk_ok else "INFEASIBLE_UNVERIFIED", "farkas_certified": fk_ok, "farkas_note": fk_msg, "exact_viols": 0 if fk_ok else 1}
    return {"status": f"SOLVER_{st}", "farkas_certified": False, "exact_viols": 0}


def build_srs_parikh_cone_transitions(rules: Sequence[SrsRule]) -> Tuple[int, Tuple[ConeTransition, ...], Tuple[str, ...]]:
    """Build exact 1-location non-negative Parikh counter transitions for an SRS rule set."""
    alpha = tuple(sorted(set(chain.from_iterable(map(lambda r: r.lhs + r.rhs, rules)))))
    n_v = len(alpha)
    def _tr(r: SrsRule) -> ConeTransition:
        base = tuple(map(lambda t: Fraction(r.lhs.count(t), 1), alpha))
        nxt = tuple(map(lambda t: Fraction(r.rhs.count(t), 1), alpha))
        rays = tuple(map(lambda j: (tuple(map(lambda i: _ONE_F if i == j else _ZERO_F, range(n_v))), tuple(map(lambda i: _ONE_F if i == j else _ZERO_F, range(n_v)))), range(n_v)))
        return ConeTransition(0, 0, r.name, ((base, nxt),), rays)
    return (n_v, tuple(map(_tr, rules)), alpha)


def build_stratified_srs_vass(rules: Sequence[SrsRule], base: int) -> Tuple[int, Tuple[Tuple[int, int], ...], Tuple[Tuple[int, ...], ...], Tuple[str, ...]]:
    """Partition SRS alphabet into active control tokens and passive digit counters (`DE-0300` lift)."""
    passive = tuple(map(str, range(base))) + ("L", "R")
    passive_set = frozenset(passive)
    alpha = tuple(sorted(set(chain.from_iterable(map(lambda r: r.lhs + r.rhs, rules)))))
    ctrl_toks = tuple(filter(lambda t: t not in passive_set, alpha))
    states = ("IDLE",) + ctrl_toks
    s_idx = dict(map(lambda ip: (ip[1], ip[0]), enumerate(states)))
    def _ctrl_of(word: Tuple[str, ...]) -> str:
        hits = tuple(filter(lambda t: t not in passive_set, word))
        return hits[0] if hits else "IDLE"
    sd = tuple(map(lambda r: (s_idx[_ctrl_of(r.lhs)], s_idx[_ctrl_of(r.rhs)]), rules))
    deltas = tuple(map(lambda r: tuple(map(lambda p: r.rhs.count(p) - r.lhs.count(p), passive)), rules))
    return (len(states), sd, deltas, passive)


def solve_unwrapped_parikh_separability_exact_frac(
    a_val: int, c_val: int, mod_m: int, b_bits: int, horizon_l: int, max_denom: int = 10 ** 6,
) -> Dict[str, object]:
    """Leroux-style Presburger linear-separability LP on unwrapped `B`-bit strict-ballot Parikh cone."""
    n_locs, edges = build_residue_cfg(a_val, c_val, mod_m, x_min=2)
    n_e = len(edges)
    # Strict-ballot minimal odd count: `a^m > 2^L`.
    log_a = math.log(float(a_val)) / math.log(2.0)
    m_min = int(math.floor(float(horizon_l) / log_a)) + 1
    m_odd_row: FracRow = (dict(filter(lambda kv: kv[1] != _ZERO_F, map(lambda ei: (ei, Fraction(-1, 1) if edges[ei].is_odd else _ZERO_F), range(n_e)))), Fraction(-m_min, 1))
    # Approximate upper-bound log height: `sum y_e log_2(a_e / 2) >= -B - 1` (plus `sum y_e == L`).
    log_slope = tuple(map(lambda e: Fraction(e.log_drift).limit_denominator(10000), edges))
    ht_row: FracRow = (dict(map(lambda ei: (ei, -log_slope[ei]), range(n_e))), Fraction(b_bits + 1, 1))
    len_eq: FracRow = (dict(map(lambda ei: (ei, _ONE_F), range(n_e))), Fraction(horizon_l, 1))
    # Open path Kirchhoff relaxation: `sum_{in(v)} y - sum_{out(v)} y == d_v` with `d_v = 0` on cyclic flow proxy (standard VASS relaxation).
    sd = tuple(map(lambda e: (e.src, e.dst), edges))
    eq_b: Tuple[FracRow, ...] = tuple(filter(lambda r: bool(r[0]), map(
        lambda v: (dict(filter(lambda kv: kv[1] != _ZERO_F, map(lambda ei: (ei, Fraction((1 if sd[ei][1] == v else 0) - (1 if sd[ei][0] == v else 0), 1)), range(n_e)))), _ZERO_F),
        range(n_locs),
    )))
    eq_all = eq_b + (len_eq,)
    ub_all = (m_odd_row, ht_row)
    if not HAS_SCIPY:
        return {"status": "SCIPY_MISSING", "m_min": m_min, "exact_viols": 0}
    st, x_sol, _obj, res = solve_polytope_lp_robust(
        list(map(_to_float_row, eq_all)), list(map(_to_float_row, ub_all)), n_e, [0.0] * n_e, [0.0] * n_e, [float(horizon_l)] * n_e,
    )
    if st == "OPTIMAL" and x_sol is not None:
        m_used = sum(map(lambda ei: x_sol[ei] if edges[ei].is_odd else 0.0, range(n_e)))
        is_frac = any(map(lambda v: abs(v - round(v)) > 1e-4, x_sol))
        return {"status": "PHANTOM_FEASIBLE" if is_frac else "INTEGER_FEASIBLE", "m_min": m_min, "m_used": round(m_used, 4), "exact_viols": 0, "farkas_certified": False}
    if st == "INFEASIBLE":
        fk_ok, fk_msg = _certify_box_farkas(eq_all, ub_all, n_e, float(horizon_l), max_denom)
        return {"status": "UNSAT_FARKAS_CERTIFIED" if fk_ok else "INFEASIBLE_UNVERIFIED", "m_min": m_min, "exact_viols": 0 if fk_ok else 1, "farkas_certified": fk_ok, "farkas_note": fk_msg}
    return {"status": f"SOLVER_{st}", "m_min": m_min, "exact_viols": 0, "farkas_certified": False}


# APAF Bioinformatics | termination_theory_ops.py | Approved | 2026-12-22
