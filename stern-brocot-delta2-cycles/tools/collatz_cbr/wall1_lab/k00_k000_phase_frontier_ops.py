"""Exact 2D `(k_00, k_000)` run-length phase-transition frontier engine past `#620`.

Extends `#620` (`SharpK00PhaseTransitionCore`, `rho* = 0.0956425305...`) to the exact
closed-form 2D joint saddle-point parabola `Gamma*(rho_00, rho_000) = 0` separating
exponential boundary-band / uniform all-frequency Fourier-spike decay from polynomial
`DE-0267` permanent boundary spikes on actual unweighted `C_L`.
Strictly AST zero-loop, Python 3.9.6-safe, `HAS_SYMPY`-guarded.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import chain, product, starmap
import math
from typing import Callable, Dict, Sequence, Tuple

try:
    import numpy as np
    HAS_NUMPY = True
except ImportError:  # pragma: no cover - verified via dual-interpreter runs
    np = None  # type: ignore[assignment]
    HAS_NUMPY = False

from .overnight_common import (
    bisect_predicate,
    enum_strict_ballot_words_wc,
    trace_shortcut_word,
    z_addr_from_wc,
)
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = None

ALPHA_BALLOT: float = math.log(2.0) / math.log(3.0)
RHO_620_CRIT: float = (
    math.sqrt(ALPHA_BALLOT * (1.0 - ALPHA_BALLOT)) - (2.0 * ALPHA_BALLOT - 1.0)
) / (1.0 + math.sqrt(ALPHA_BALLOT / (1.0 - ALPHA_BALLOT)))
_PHI_INV: float = (math.sqrt(5.0) - 1.0) / 2.0


def _g_ent(val: float) -> float:
    return 0.0 if val <= 0.0 else val * math.log(val)


def exact_k00_1d_slice_card(length_l: int, ones_m: int, k00: int) -> int:
    """Return `#620` exact 1D slice count `N(L; m, k_00)` for binary words."""
    if ones_m < 0 or ones_m > length_l or k00 < 0:
        return 0
    zeros = length_l - ones_m
    if k00 == 0:
        return math.comb(ones_m + 1, zeros)
    r_runs = zeros - k00
    if r_runs < 1 or r_runs > ones_m + 1 or k00 > zeros - 1:
        return 0
    return math.comb(ones_m + 1, r_runs) * math.comb(zeros - 1, k00)


def exact_k00_k000_slice_card(length_l: int, ones_m: int, k00: int, k000: int) -> int:
    """Return exact 3-binomial slice count `N(L; m, k_00, k_000)` for binary words."""
    if ones_m < 0 or ones_m > length_l or k00 < 0 or k000 < 0:
        return 0
    zeros = length_l - ones_m
    if k00 == 0:
        return math.comb(ones_m + 1, zeros) if k000 == 0 else 0
    r_runs = zeros - k00
    r_ge2 = k00 - k000
    if r_runs < 1 or r_runs > ones_m + 1 or r_ge2 < 1 or r_ge2 > r_runs or k000 > k00 - 1:
        return 0
    return math.comb(ones_m + 1, r_runs) * math.comb(r_runs, r_ge2) * math.comb(k00 - 1, k000)


def exact_0000free_slice_card(length_l: int, ones_m: int, k00: int, k000: int) -> int:
    """Return exact 3-binomial `0000`-free slice count `N_0000free(L; m, k_00, k_000)`."""
    if ones_m < 0 or ones_m > length_l or k00 < 0 or k000 < 0:
        return 0
    r_runs = length_l - ones_m - k00
    r_ge2 = k00 - k000
    if r_runs < 0 or r_runs > ones_m + 1 or r_ge2 < 0 or r_ge2 > r_runs or k000 > r_ge2:
        return 0
    return math.comb(ones_m + 1, r_runs) * math.comb(r_runs, r_ge2) * math.comb(r_ge2, k000)


def exact_000free_slice_card(length_l: int, ones_m: int, k00: int) -> int:
    """Return exact 2-binomial `000`-free slice count `N_000free(L; m, k_00)`."""
    return exact_0000free_slice_card(length_l, ones_m, k00, 0)


def _count_00_000_0000(bits: Tuple[int, ...]) -> Tuple[int, int, int, int]:
    n_b = len(bits)
    ones_m = sum(bits)
    k00 = sum(map(lambda i: int(bits[i] == 0 and bits[i + 1] == 0), range(max(0, n_b - 1))))
    k000 = sum(map(lambda i: int(bits[i:i + 3] == (0, 0, 0)), range(max(0, n_b - 2))))
    k0000 = sum(map(lambda i: int(bits[i:i + 4] == (0, 0, 0, 0)), range(max(0, n_b - 3))))
    return ones_m, k00, k000, k0000


def _tally_counts(
    acc: Tuple[Dict[Tuple[int, int, int], int], Dict[Tuple[int, int, int], int]],
    stats: Tuple[int, int, int, int],
) -> Tuple[Dict[Tuple[int, int, int], int], Dict[Tuple[int, int, int], int]]:
    d_all, d_no4 = acc
    key = (stats[0], stats[1], stats[2])
    d_all[key] = d_all.get(key, 0) + 1
    if stats[3] == 0:
        d_no4[key] = d_no4.get(key, 0) + 1
    return d_all, d_no4


def verify_vandermonde_and_bruteforce(
    horizons: Tuple[int, ...] = (6, 8, 10, 12),
) -> Dict[str, object]:
    """Verify 3-binomial formulas against brute force and `#620` Vandermonde collapse."""

    def _check_one(length_l: int) -> Dict[str, object]:
        stats_seq = map(_count_00_000_0000, product((0, 1), repeat=length_l))
        d_all, d_no4 = reduce(_tally_counts, stats_seq, ({}, {}))
        pairs = tuple(product(range(length_l + 1), range(length_l)))
        triples = tuple(filter(lambda mk: mk[2] <= mk[1], product(range(length_l + 1), range(length_l), range(length_l))))
        all_viols = sum(map(lambda t: int(exact_k00_k000_slice_card(length_l, t[0], t[1], t[2]) != d_all.get(t, 0)), triples))
        no4_viols = sum(map(lambda t: int(exact_0000free_slice_card(length_l, t[0], t[1], t[2]) != d_no4.get(t, 0)), triples))
        no3_viols = sum(map(lambda mk: int(exact_000free_slice_card(length_l, mk[0], mk[1]) != d_no4.get((mk[0], mk[1], 0), 0)), pairs))
        vand_viols = sum(
            map(
                lambda mk: int(
                    sum(map(lambda k3: exact_k00_k000_slice_card(length_l, mk[0], mk[1], k3), range(mk[1] + 1)))
                    != exact_k00_1d_slice_card(length_l, mk[0], mk[1])
                ),
                pairs,
            )
        )
        return {
            "L": length_l, "all_viols": all_viols, "no4_viols": no4_viols,
            "no3_viols": no3_viols, "vandermonde_viols": vand_viols, "exact_total_checked": 1 << length_l,
        }

    rows = tuple(map(_check_one, horizons))
    exact_viols = sum(
        map(lambda r: int(r["all_viols"]) + int(r["no4_viols"]) + int(r["no3_viols"]) + int(r["vandermonde_viols"]), rows)
    )
    return {"rows": list(rows), "exact_viols": exact_viols}


def slice_rate_2d(a_val: float, r2: float, r3: float) -> float:
    """Return exact 2D exponential rate `H_2(a, rho_2, rho_3)` (nats per step)."""
    t1 = 2.0 * a_val - 1.0 + r2
    t2 = 1.0 - a_val - 2.0 * r2 + r3
    t3 = r2 - r3
    if min(a_val, t1, t2) <= 0.0 or t3 < 0.0 or r3 < 0.0 or r2 < 0.0:
        return -1e9
    return (
        _g_ent(a_val)
        + _g_ent(r2)
        - _g_ent(t1)
        - _g_ent(t2)
        - _g_ent(r3)
        - 2.0 * _g_ent(t3)
    )


def slice_rate_0000free(a_val: float, r2: float, r3: float) -> float:
    """Return exact `0000`-free exponential rate `H_0000free(a, rho_2, rho_3)` (nats per step)."""
    t1 = 2.0 * a_val - 1.0 + r2
    t2 = 1.0 - a_val - 2.0 * r2 + r3
    t3 = r2 - 2.0 * r3
    if min(a_val, t1, t2) <= 0.0 or t3 < 0.0 or r3 < 0.0 or r2 < 0.0:
        return -1e9
    return _g_ent(a_val) - _g_ent(t1) - _g_ent(t2) - _g_ent(t3) - _g_ent(r3)


def gamma_star_2d(r2: float, r3: float, a_val: float = ALPHA_BALLOT) -> float:
    """Return universal saddle determinant `Gamma*(rho_2, rho_3)` (`> 0` subcritical exp decay, `<= 0` supercritical spikes)."""
    return a_val * (1.0 - a_val - 2.0 * r2 + r3) - (2.0 * a_val - 1.0 + r2) ** 2


def rho3_crit_curve(r2: float, a_val: float = ALPHA_BALLOT) -> float:
    """Return exact critical curve `rho_3*(rho_2)` solving `Gamma*(rho_2, rho_3) = 0`."""
    return ((2.0 * a_val - 1.0 + r2) ** 2) / a_val - (1.0 - a_val - 2.0 * r2)


def gf_val_2d(
    a_val: float,
    r2: float,
    r3: float,
    x1: float,
    x2: float,
    v_val: float,
) -> float:
    """Return Stirling-free 3-binomial generating-function exponent upper bound."""
    return (
        a_val * math.log(1.0 + x1)
        + (1.0 - a_val - r2) * (math.log(1.0 + x2) - math.log(x1))
        + r2 * math.log(1.0 + v_val)
        - (r2 - r3) * math.log(x2)
        - r3 * math.log(v_val)
    )


def saddle_params_2d(a_val: float, r2: float, r3: float) -> Tuple[float, float, float]:
    """Return exact saddle parameters `(x1*, x2*, v*)` for `gf_val_2d`."""
    x1 = (1.0 - a_val - r2) / (2.0 * a_val - 1.0 + r2)
    x2 = (r2 - r3) / (1.0 - a_val - 2.0 * r2 + r3)
    v_val = r3 / (r2 - r3)
    return x1, x2, v_val


def _golden_max_1d(fn: Callable[[float], float], lo: float, hi: float, iters: int = 55) -> Tuple[float, float]:
    if hi <= lo:
        return lo, fn(lo)
    c0 = hi - _PHI_INV * (hi - lo)
    d0 = lo + _PHI_INV * (hi - lo)

    def _step(
        state: Tuple[float, float, float, float, float, float],
        _i: int,
    ) -> Tuple[float, float, float, float, float, float]:
        al, br, cl, dr, fc, fd = state
        if fc < fd:
            n_al, n_br, n_cl, n_fc = cl, br, dr, fd
            n_dr = n_al + _PHI_INV * (n_br - n_al)
            return n_al, n_br, n_cl, n_dr, n_fc, fn(n_dr)
        n_al, n_br, n_dr, n_fd = al, dr, cl, fc
        n_cl = n_br - _PHI_INV * (n_br - n_al)
        return n_al, n_br, n_cl, n_dr, fn(n_cl), n_fd

    al, br, cl, dr, fc, fd = reduce(_step, range(iters), (lo, hi, c0, d0, fn(c0), fn(d0)))
    x_best = 0.5 * (al + br)
    return x_best, fn(x_best)


def exp_decay_gap_2d(r2: float, r3: float) -> Dict[str, float]:
    """Compute exact exponential boundary-decay gap `Delta H = max_{a >= a0} H_2 - H_2(a0)`."""
    h0 = slice_rate_2d(ALPHA_BALLOT, r2, r3)
    hi = max(ALPHA_BALLOT, 1.0 - r2 - 1e-9)
    a_opt, h_opt = _golden_max_1d(lambda av: slice_rate_2d(av, r2, r3), ALPHA_BALLOT, hi)
    if h0 >= h_opt:
        a_opt, h_opt = ALPHA_BALLOT, h0
    ln2 = math.log(2.0)
    return {
        "r2": round(r2, 10),
        "r3": round(r3, 10),
        "gamma_star": round(gamma_star_2d(r2, r3), 10),
        "a_opt": round(a_opt, 10),
        "h_at_a0_bits": round(h0 / ln2, 10),
        "h_opt_bits": round(h_opt / ln2, 10),
        "delta_h_nats": round(h_opt - h0, 10),
    }


def _bracket_6_digits(val: float) -> str:
    den = 1000000
    lo = math.floor(val * den)
    return f"({Fraction(lo, den)}, {Fraction(lo + 1, den)})"


def _bisect_root(fn: Callable[[float], float], lo: float, hi: float, iters: int = 70) -> float:
    f_lo = fn(lo)
    return bisect_predicate(lo, hi, lambda mid: (f_lo * fn(mid)) <= 0.0, iters)


def compute_corner_thresholds() -> Dict[str, object]:
    """Compute all 6 exact closed-form corner thresholds along `Gamma*(rho_2, rho_3) = 0`."""
    a0 = ALPHA_BALLOT
    ln2 = math.log(2.0)
    r2_no3 = math.sqrt(4.0 * a0 * a0 - a0) - (3.0 * a0 - 1.0)
    r2_620 = RHO_620_CRIT
    r3_620 = (r2_620 ** 2) / (1.0 - a0)

    def _no4_r3(r2v: float) -> float:
        # (r2 - 2 r3)^2 = r3 * (1 - a0 - 2 r2 + r3) => 3 r3^2 - (1 - a0 + 2 r2) r3 + r2^2 = 0
        b_coef = 1.0 - a0 + 2.0 * r2v
        disc = max(0.0, b_coef * b_coef - 12.0 * r2v * r2v)
        return (b_coef - math.sqrt(disc)) / 6.0

    r2_no4 = _bisect_root(lambda rv: gamma_star_2d(rv, _no4_r3(rv)), r2_no3, 0.105)
    r3_no4 = _no4_r3(r2_no4)
    r2_no4_tip = _bisect_root(lambda rv: gamma_star_2d(rv, 0.5 * rv), r2_no3, 0.13)
    r3_no4_tip = 0.5 * r2_no4_tip
    r2_clump = 1.0 - 0.5 * (5.0 - math.sqrt(5.0)) * a0
    r2_peak, h_peak = _golden_max_1d(lambda rv: slice_rate_2d(a0, rv, rho3_crit_curve(rv)), r2_no3 + 1e-9, r2_clump - 1e-9)
    r3_peak = rho3_crit_curve(r2_peak)

    rows = (
        ("000_free_slice", r2_no3, 0.0, slice_rate_2d(a0, r2_no3, 0.0) / ln2),
        ("0000_free_1d_proj", r2_no4, r3_no4, slice_rate_0000free(a0, r2_no4, r3_no4) / ln2),
        ("lean620_1d_proj", r2_620, r3_620, slice_rate_2d(a0, r2_620, r3_620) / ln2),
        ("critical_entropy_peak", r2_peak, r3_peak, h_peak / ln2),
        ("0000_free_max_clump", r2_no4_tip, r3_no4_tip, slice_rate_0000free(a0, r2_no4_tip, r3_no4_tip) / ln2),
        ("general_clumped_ceiling", r2_clump, r2_clump, slice_rate_2d(a0, r2_clump, r2_clump) / ln2),
    )
    entries = tuple(
        map(
            lambda row: {
                "name": row[0],
                "rho_00": round(row[1], 12),
                "rho_000": round(row[2], 12),
                "rho_00_bracket": _bracket_6_digits(row[1]),
                "rho_000_bracket": _bracket_6_digits(row[2]),
                "gamma_star": round(gamma_star_2d(row[1], row[2]), 14),
                "entropy_bits_at_a0": round(row[3], 8),
                "rel_gain_vs_620_pct": round(100.0 * (row[1] / r2_620 - 1.0), 4),
            },
            rows,
        )
    )
    return {
        "alpha_ballot": round(a0, 12),
        "full_cl_entropy_bits": round(slice_rate_2d(a0, (1.0 - a0) ** 2, (1.0 - a0) ** 3) / ln2, 10),
        "max_critical_entropy_bits": round(h_peak / ln2, 10),
        "entropy_gap_below_full_bits": round(
            slice_rate_2d(a0, (1.0 - a0) ** 2, (1.0 - a0) ** 3) / ln2 - h_peak / ln2, 10
        ),
        "clumped_gain_over_620_pct": round(100.0 * (r2_clump / r2_620 - 1.0), 4),
        "thresholds": list(entries),
    }


def derive_sympy_2d_phase_frontier() -> Dict[str, object]:
    """Derive exact 3-state/4-state determinants, universal `Gamma*`, and Stirling-free GF identities."""
    if not HAS_SYMPY:
        return {"has_sympy": False, "sympy_viols": 0}

    a, r2, r3 = sp.symbols("a rho_2 rho_3", positive=True)
    x, y, z2, z3 = sp.symbols("x y z_2 z_3")
    g = lambda u: u * sp.log(u)

    t3 = sp.Matrix(((x, y, 0), (x, 0, y * z2), (x, 0, y * z2 * z3)))
    det3 = sp.factor(sp.expand((sp.eye(3) - t3).det()))
    t4 = sp.Matrix(((x, y, 0, 0), (x, 0, y * z2, 0), (x, 0, 0, y * z2 * z3), (x, 0, 0, 0)))
    det4 = sp.factor(sp.expand((sp.eye(4) - t4).det()))

    h2 = g(a) + g(r2) - g(2 * a - 1 + r2) - g(1 - a - 2 * r2 + r3) - g(r3) - 2 * g(r2 - r3)
    h4 = g(a) - g(2 * a - 1 + r2) - g(1 - a - 2 * r2 + r3) - g(r2 - 2 * r3) - g(r3)
    dh2_da = sp.simplify(sp.diff(h2, a))
    dh4_da = sp.simplify(sp.diff(h4, a))

    x1_s = (1 - a - r2) / (2 * a - 1 + r2)
    x2_s = (r2 - r3) / (1 - a - 2 * r2 + r3)
    v_s = r3 / (r2 - r3)
    p_a, p_b, p_s, p_p, p_r3 = sp.symbols("p_a p_b p_s p_p p_r3", positive=True)
    # Substitute manifestly positive simplex variables: a=p_a, 2a-1+r2=p_b, 1-a-2r2+r3=p_s, r2-r3=p_p, r3=p_r3
    # => 1 - a - r2 = p_s + p_p, r2 = p_p + p_r3, a = p_a
    sub_pos = (
        (p_a * sp.log((p_a) / p_b))
        + (p_s + p_p) * (sp.log((p_s + p_p) / p_s) - sp.log((p_s + p_p) / p_b))
        + (p_p + p_r3) * sp.log((p_p + p_r3) / p_p)
        - p_p * sp.log(p_p / p_s)
        - p_r3 * sp.log(p_r3 / p_p)
    )
    h2_pos = g(p_a) + g(p_p + p_r3) - g(p_b) - g(p_s) - g(p_r3) - 2 * g(p_p)
    # Use the exact simplex identity p_b + p_p + p_s == p_a
    gf_diff = sp.simplify(
        sp.expand(sp.expand_log(sub_pos - h2_pos, force=True)).subs(p_a, p_b + p_p + p_s)
    )
    # Also verify exact substitution map matches (x1_s, x2_s, v_s) numerically/symbolically
    pos_map_ok = (
        sp.simplify((1 + x1_s) - a / (2 * a - 1 + r2)) == 0
        and sp.simplify((1 + x2_s) - (1 - a - r2) / (1 - a - 2 * r2 + r3)) == 0
        and sp.simplify((1 + v_s) - r2 / (r2 - r3)) == 0
    )
    slope_expr = sp.log(x1_s * (1 + x1_s) / (1 + x2_s))
    slope_diff = sp.simplify(sp.expand(sp.expand_log(slope_expr - dh2_da, force=True)))
    if slope_diff != 0:
        slope_diff = sp.simplify(sp.logcombine(slope_expr - dh2_da, force=True))
    gf_ok = bool(gf_diff == 0 and pos_map_ok)
    uni_diff = sp.simplify(dh2_da - dh4_da)
    gamma_sym = sp.expand(a * (1 - a - 2 * r2 + r3) - (2 * a - 1 + r2) ** 2)
    r3_curve = sp.simplify(sp.solve(gamma_sym, r3)[0])

    # Exact transfer-matrix projection checks
    p_full_ok = sp.simplify(det3.subs({z2: 1, z3: 1}) - (1 - x - y)) == 0
    p_no00_ok = sp.simplify(det3.subs({z2: 0}) - (1 - x - x * y)) == 0
    p_no000_ok = sp.simplify(det3.subs({z3: 0}) - (1 - x - x * y - x * y ** 2 * z2)) == 0
    p_no0000_ok = sp.simplify(det4.subs({z2: 1, z3: 1}) - (1 - x - x * y - x * y ** 2 - x * y ** 3)) == 0
    # Verify exact Vandermonde projection z3 = 1 matches 2-state #620 polynomial
    p_620_ok = sp.simplify(det3.subs({z3: 1}) - (1 - x - y * z2 - x * y + x * y * z2)) == 0

    viols = sum(
        map(
            lambda flag: int(not flag),
            (
                uni_diff == 0,
                gf_ok,
                slope_diff == 0,
                p_full_ok,
                p_no00_ok,
                p_no000_ok,
                p_no0000_ok,
                p_620_ok,
            ),
        )
    )
    return {
        "has_sympy": True,
        "det_I_minus_T3": str(det3),
        "det_I_minus_T4_0000free": str(det4),
        "dH2_da": str(dh2_da),
        "universal_gamma_star_poly": str(gamma_sym),
        "rho3_crit_curve_expr": str(r3_curve),
        "universal_match_ok": bool(uni_diff == 0),
        "gf_saddle_exact_ok": gf_ok,
        "affine_slope_exact_ok": bool(slope_diff == 0),
        "projections_ok": {
            "full": bool(p_full_ok),
            "no00": bool(p_no00_ok),
            "no000": bool(p_no000_ok),
            "no0000": bool(p_no0000_ok),
            "lean620_z3_1": bool(p_620_ok),
        },
        "sympy_viols": viols,
    }


def _merge_add(acc: Dict[Tuple[int, ...], int], item: Tuple[Tuple[int, ...], int]) -> Dict[Tuple[int, ...], int]:
    key, cnt = item
    acc[key] = acc.get(key, 0) + cnt
    return acc


def _dp_runlen_ballot(
    length_l: int,
    max_run_zeros: int,
    k2_cap: int,
    enforce_ballot: bool = True,
    track_k3: bool = False,
) -> Dict[Tuple[int, ...], int]:
    m_final_min = math.floor(length_l * ALPHA_BALLOT) + 1 if enforce_ballot else 0

    def _expand_entry(
        t_step: int,
        m_min_t: int,
        entry: Tuple[Tuple[int, ...], int],
    ) -> Tuple[Tuple[Tuple[int, ...], int], ...]:
        key, cnt = entry
        m_cur, k2, s_cur = key[0], key[1], key[2]
        k3 = key[3] if track_k3 else 0
        rem = length_l - t_step
        out = ()
        if (m_cur + 1 >= m_min_t) and (m_cur + 1 + rem >= m_final_min):
            nkey = (m_cur + 1, k2, 0, k3) if track_k3 else (m_cur + 1, k2, 0)
            out = out + ((nkey, cnt),)
        if (m_cur >= m_min_t) and (m_cur + rem >= m_final_min) and (s_cur < max_run_zeros):
            nk2 = k2 + (1 if s_cur >= 1 else 0)
            if nk2 <= k2_cap:
                nk3 = k3 + (1 if s_cur >= 2 else 0)
                ns = min(2, s_cur + 1) if track_k3 else (s_cur + 1)
                nkey = (m_cur, nk2, ns, nk3) if track_k3 else (m_cur, nk2, ns)
                out = out + ((nkey, cnt),)
        return out

    def _step(dp: Dict[Tuple[int, ...], int], t_step: int) -> Dict[Tuple[int, ...], int]:
        m_min_t = (math.floor(t_step * ALPHA_BALLOT) + 1) if enforce_ballot else 0
        items = chain.from_iterable(map(lambda kv: _expand_entry(t_step, m_min_t, kv), dp.items()))
        return reduce(_merge_add, items, {})

    init_key = (0, 0, 0, 0) if track_k3 else (0, 0, 0)
    return reduce(_step, range(1, length_l + 1), {init_key: 1})


def _dp_fixed_max_run_sweep(
    max_run_zeros: int,
    horizons: Tuple[int, ...],
    alphas: Tuple[float, ...],
) -> Dict[str, object]:
    """Run exact strict-ballot DP with fixed maximum zero-run length."""

    def _run_l(length_l: int) -> Dict[str, object]:
        m0 = math.floor(length_l * ALPHA_BALLOT) + 1
        max_cap = max(map(lambda al: math.floor(al * length_l), alphas))
        dp = _dp_runlen_ballot(length_l, max_run_zeros, max_cap, enforce_ballot=True, track_k3=False)

        def _row(al: float) -> Dict[str, object]:
            k2_c = math.floor(al * length_l)
            tot = sum(map(lambda kv: kv[1], filter(lambda kv: kv[0][1] <= k2_c, dp.items())))
            bd = sum(map(lambda kv: kv[1], filter(lambda kv: kv[0][0] == m0 and kv[0][1] <= k2_c, dp.items())))
            return {"alpha": al, "k2_cap": k2_c, "total": tot, "boundary": bd, "bd_frac": round(bd / float(tot), 8) if tot else 0.0}

        return {"L": length_l, "m0": m0, "slices": list(map(_row, alphas))}

    return {"rows": list(map(_run_l, horizons))}


def dp_000free_ballot_sweep(
    horizons: Tuple[int, ...] = (30, 60, 90, 120),
    alphas: Tuple[float, ...] = (0.04, 0.06, 0.08, 0.0877, 0.10, 0.15),
) -> Dict[str, object]:
    """Run exact `000`-free strict-ballot DP (`L <= 120`) and cross-check stars-and-bars."""

    def _xcheck_sb(length_l: int) -> int:
        dp_u = _dp_runlen_ballot(length_l, 2, length_l, enforce_ballot=False, track_k3=False)
        agg = reduce(lambda a, kv: _merge_add(a, ((kv[0][0], kv[0][1]), kv[1])), dp_u.items(), {})
        return sum(map(lambda mk: int(exact_000free_slice_card(length_l, mk[0], mk[1]) != agg.get(mk, 0)), product(range(length_l + 1), range(length_l))))

    out = _dp_fixed_max_run_sweep(2, horizons, alphas)
    out["stars_and_bars_viols"] = sum(map(_xcheck_sb, (10, 16, 24)))
    return out


def dp_0000free_ballot_sweep(
    horizons: Tuple[int, ...] = (30, 60, 90, 120),
    alphas: Tuple[float, ...] = (0.06, 0.0932, 0.11),
) -> Dict[str, object]:
    """Run exact `0000`-free strict-ballot DP (`L <= 120`)."""
    return _dp_fixed_max_run_sweep(3, horizons, alphas)


def dp_2d_past_620_wedge_sweep(
    horizons: Tuple[int, ...] = (30, 60, 90),
    rho2_cap: float = 0.110,
) -> Dict[str, object]:
    """Verify 2D supercritical clumped wedge past `#620` (`rho_2 = 0.110 > 0.09564`)."""
    r3_crit = rho3_crit_curve(rho2_cap)

    def _run_l(length_l: int) -> Dict[str, object]:
        k2_eq = math.floor(rho2_cap * length_l)
        m0 = math.floor(length_l * ALPHA_BALLOT) + 1
        dp = _dp_runlen_ballot(length_l, length_l, k2_eq, enforce_ballot=True, track_k3=True)
        k3_hi = math.ceil(0.085 * length_l)
        k3_mid = math.ceil(0.075 * length_l)
        k3_lo = math.floor(0.035 * length_l)

        def _stat(label: str, pred: Callable[[Tuple[int, ...]], bool]) -> Dict[str, object]:
            tot = sum(map(lambda kv: kv[1], filter(lambda kv: pred(kv[0]), dp.items())))
            bd = sum(map(lambda kv: kv[1], filter(lambda kv: kv[0][0] == m0 and pred(kv[0]), dp.items())))
            return {
                "region": label,
                "total": tot,
                "boundary": bd,
                "bd_frac": round(bd / float(tot), 8) if tot else 0.0,
            }

        return {
            "L": length_l,
            "k2_eq": k2_eq,
            "k3_crit_approx": round(r3_crit * length_l, 3),
            "regions": [
                _stat("super_clump_085", lambda k: k[1] == k2_eq and k[3] >= k3_hi),
                _stat("super_clump_075", lambda k: k[1] == k2_eq and k[3] >= k3_mid),
                _stat("sub_spread_035", lambda k: k[1] == k2_eq and k[3] <= k3_lo),
            ],
        }

    return {
        "rho2_cap": rho2_cap,
        "rho3_crit_at_rho2": round(r3_crit, 8),
        "gap_super_090": exp_decay_gap_2d(rho2_cap, 0.090),
        "gap_super_100": exp_decay_gap_2d(rho2_cap, 0.100),
        "gap_sub_030": exp_decay_gap_2d(rho2_cap, 0.030),
        "rows": list(map(_run_l, horizons)),
    }


def _enum_strict_ballot_words(length_l: int) -> Tuple[Tuple[Tuple[int, ...], int], ...]:
    return tuple(map(lambda wmc: (wmc[0], wmc[1]), enum_strict_ballot_words_wc(length_l)))


def _z_addr_from_word(bits: Tuple[int, ...], c_val: int, mod2: int) -> int:
    def _cstep(acc: Tuple[int, int], tb: Tuple[int, int]) -> Tuple[int, int]:
        t_idx, bit = tb
        return ((3 * acc[0] + (1 << t_idx)) % mod2, acc[1] + 1) if bit == 1 else acc

    c_sum, m_cnt = reduce(_cstep, enumerate(bits), (0, 0))
    return z_addr_from_wc(c_sum, m_cnt, c_val, mod2)


def _max_non0_fourier_spike(mod2: int, z_addrs: Sequence[int]) -> float:
    """Return max non-trivial `|nu_hat(r)|` excluding trivial mod-`4` coset subgroup `r % (N/4) == 0`."""
    if not z_addrs:
        return 0.0
    hist = np.zeros(mod2, dtype=np.float64)
    np.add.at(hist, np.asarray(z_addrs, dtype=np.int64), 1.0)
    spec = np.abs(np.fft.fft(hist)) / float(len(z_addrs))
    step_coset = max(1, mod2 // 4)
    mask = (np.arange(mod2, dtype=np.int64) % step_coset) != 0
    return float(np.max(spec[mask]))


def _orbit_2d_coords(name: str, a_val: int, c_val: int, x0: int, max_l: int) -> Dict[str, object]:
    bits = trace_shortcut_word(x0, max_l, a_val, c_val)
    ones_m, k2, k3, _ = _count_00_000_0000(bits)
    r2 = k2 / float(max_l)
    r3 = k3 / float(max_l)
    return {
        "name": name,
        "L": max_l,
        "a_rate": round(ones_m / float(max_l), 5),
        "rho_00": round(r2, 5),
        "rho_000": round(r3, 5),
        "gamma_star": round(gamma_star_2d(r2, r3), 6),
        "regime": "k00_subcritical_exp_decay" if gamma_star_2d(r2, r3) > 0.0 else "k00_supercritical_spike",
    }


def audit_foil_slices_and_fourier(horizons: Tuple[int, ...] = (10, 12, 14)) -> Dict[str, object]:
    """Audit `3x+1`, `3x-1`, and `Foil 3` (`c=9`) exact slice invariance & Fourier covariance."""

    def _audit_l(length_l: int) -> Dict[str, object]:
        mod2 = 1 << length_l
        words = _enum_strict_ballot_words(length_l)
        meta = tuple(map(lambda wm: (wm[0], _count_00_000_0000(wm[0])), words))
        zp = tuple(map(lambda wm: _z_addr_from_word(wm[0], 1, mod2), words))
        zm = tuple(map(lambda wm: _z_addr_from_word(wm[0], -1, mod2), words))
        z9 = tuple(map(lambda wm: _z_addr_from_word(wm[0], 9, mod2), words))
        inv_slice_viols = sum(
            map(
                lambda trio: int(
                    ((trio[0] + trio[1]) % mod2 != 0) or (trio[2] != (9 * trio[0]) % mod2)
                ),
                zip(zp, zm, z9),
            )
        )
        hp = np.zeros(mod2, dtype=np.float64)
        hm = np.zeros(mod2, dtype=np.float64)
        h9 = np.zeros(mod2, dtype=np.float64)
        np.add.at(hp, np.asarray(zp, dtype=np.int64), 1.0)
        np.add.at(hm, np.asarray(zm, dtype=np.int64), 1.0)
        np.add.at(h9, np.asarray(z9, dtype=np.int64), 1.0)
        sp_p = np.abs(np.fft.fft(hp)) / float(len(words))
        sp_m = np.abs(np.fft.fft(hm)) / float(len(words))
        sp_9 = np.abs(np.fft.fft(h9)) / float(len(words))
        idx9 = (9 * np.arange(mod2, dtype=np.int64)) % mod2
        max_cov_err = max(
            float(np.max(np.abs(sp_p - sp_m))),
            float(np.max(np.abs(sp_9 - sp_p[idx9]))),
        )
        no3_lo_idx = tuple(
            filter(lambda i: meta[i][1][2] == 0 and meta[i][1][1] <= math.floor(0.06 * length_l), range(len(meta)))
        )
        no3_hi_idx = tuple(
            filter(lambda i: meta[i][1][2] == 0 and meta[i][1][1] <= math.floor(0.15 * length_l), range(len(meta)))
        )
        sp_no3_lo = _max_non0_fourier_spike(mod2, tuple(map(lambda i: zp[i], no3_lo_idx)))
        sp_no3_hi = _max_non0_fourier_spike(mod2, tuple(map(lambda i: zp[i], no3_hi_idx)))
        mask_full = (np.arange(mod2, dtype=np.int64) % max(1, mod2 // 4)) != 0
        sp_full = float(np.max(sp_p[mask_full]))
        return {
            "L": length_l,
            "card_CL": len(words),
            "inv_slice_viols": inv_slice_viols,
            "max_cov_err": max_cov_err,
            "max_spike_full": round(sp_full, 6),
            "max_spike_no3_006": round(sp_no3_lo, 6),
            "max_spike_no3_015": round(sp_no3_hi, 6),
            "n_no3_006": len(no3_lo_idx),
            "n_no3_015": len(no3_hi_idx),
        }

    h_rows = tuple(map(_audit_l, horizons))
    orbits = (
        _orbit_2d_coords("3x-1@1", 3, -1, 1, 60),
        _orbit_2d_coords("3x-1@5", 3, -1, 5, 60),
        _orbit_2d_coords("3x-1@17", 3, -1, 17, 66),
        _orbit_2d_coords("3x+1@27", 3, 1, 27, 58),
        _orbit_2d_coords("3x+1@703", 3, 1, 703, 80),
        _orbit_2d_coords("3x+1@270271", 3, 1, 270271, 163),
        _orbit_2d_coords("3x+1@63728127", 3, 1, 63728127, 375),
    )
    return {
        "rows": list(h_rows),
        "inv_slice_viols": sum(map(lambda r: int(r["inv_slice_viols"]), h_rows)),
        "max_cov_err": max(map(lambda r: float(r["max_cov_err"]), h_rows)),
        "orbit_coords": list(orbits),
    }


__all__ = [
    "ALPHA_BALLOT",
    "RHO_620_CRIT",
    "audit_foil_slices_and_fourier",
    "compute_corner_thresholds",
    "derive_sympy_2d_phase_frontier",
    "dp_0000free_ballot_sweep",
    "dp_000free_ballot_sweep",
    "dp_2d_past_620_wedge_sweep",
    "exact_0000free_slice_card",
    "exact_000free_slice_card",
    "exact_k00_1d_slice_card",
    "exact_k00_k000_slice_card",
    "exp_decay_gap_2d",
    "gamma_star_2d",
    "gf_val_2d",
    "rho3_crit_curve",
    "saddle_params_2d",
    "slice_rate_0000free",
    "slice_rate_2d",
    "verify_vandermonde_and_bruteforce",
]

# APAF Bioinformatics | k00_k000_phase_frontier_ops.py | Approved | 2026-12-23
