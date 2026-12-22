"""Exact mod-p Kloosterman, Salie, and cross-step hyperbolic-sum primitives.

Supports `p in {5, 7, 11, 13, 17, 19, 29, 31}` with `Counter`-compressed evaluation:
- Complete Kloosterman `K(a, b; p)` and Salie `S(a, b; p)` sums with closed-form and
  surgical SymPy verification (`sympy_verify_salie_identities`).
- Exact geometric-`v_2` Haar baselines for Syracuse step-to-step coupling.
- Single-step `H_p^{(c)}` (`K4` collapse verification + phase-aligned excess),
  non-reducible Syracuse `e((a x_t + b x_{t+1}^{-1}) / p)`, and general pair sums
  (leaf-to-output `(z_L, x_L)` and lag-1 `(x_t, 3 x_{t+1} + c)`).
- Deep-orbit extraction supporting arbitrary `a_val` (`a = 3` and `Foil 2` `a = 5`),
  plus height-parity (`Null R1`) and geometric-`v_2` Haar (`Null_Haar_Syr`) controls.
"""

from __future__ import annotations

import cmath
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
import math
import random
from typing import Dict, Optional, Sequence, Tuple

from .grid2d import v2
from .odd_jacobi_newton_ops import jacobi_symbol
from .signed_transport_zsigmondy_ops import mult_order_mod_prime
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = None

__all__ = (
    "HYPERBOLIC_PRIMES_R10",
    "closed_form_salie_modp",
    "complete_kloosterman_modp",
    "complete_salie_modp",
    "default_modp_freq_pairs",
    "eval_cross_step_hyperbolic_modp",
    "eval_pair_hyperbolic_modp",
    "eval_syracuse_step_hyperbolic_modp",
    "extract_deep_orbit_states",
    "sample_matched_orbit_null_modp",
    "sympy_verify_salie_identities",
    "syracuse_haar_geom_baseline_modp",
)

HYPERBOLIC_PRIMES_R10: Tuple[int, ...] = (5, 7, 11, 13, 17, 19, 29, 31)


def _ep(num_val: int, p_val: int) -> complex:
    return cmath.rect(1.0, (2.0 * math.pi * float(num_val % p_val)) / float(p_val))


@lru_cache(maxsize=8192)
def complete_kloosterman_modp(a_val: int, b_val: int, p_val: int) -> complex:
    """Return exact complete Kloosterman sum `sum_{x=1}^{p-1} e((a x + b x^{-1}) / p)`."""
    a_m, b_m = a_val % p_val, b_val % p_val
    return sum(map(lambda x: _ep(a_m * x + b_m * pow(x, -1, p_val), p_val), range(1, p_val)), 0.0j)


@lru_cache(maxsize=8192)
def complete_salie_modp(a_val: int, b_val: int, p_val: int) -> complex:
    """Return exact complete Salie sum `sum_{x=1}^{p-1} (x/p) e((a x + b x^{-1}) / p)`."""
    a_m, b_m = a_val % p_val, b_val % p_val
    return sum(
        map(lambda x: float(jacobi_symbol(x, p_val)) * _ep(a_m * x + b_m * pow(x, -1, p_val), p_val), range(1, p_val)),
        0.0j,
    )


def _sqrt_modp(val: int, p_val: int) -> Optional[int]:
    t_m = val % p_val
    hits = tuple(filter(lambda u: (u * u) % p_val == t_m, range(p_val)))
    return hits[0] if hits else None


def closed_form_salie_modp(a_val: int, b_val: int, p_val: int) -> complex:
    """Return closed-form Salie sum `S(a, b; p)` for odd prime `p_val`."""
    a_m, b_m = a_val % p_val, b_val % p_val
    if a_m == 0 and b_m == 0:
        return 0.0j
    eps_p = 1.0 + 0.0j if (p_val & 3) == 1 else 1.0j
    if b_m == 0:
        return eps_p * math.sqrt(float(p_val)) * float(jacobi_symbol(a_m, p_val))
    if a_m == 0:
        return eps_p * math.sqrt(float(p_val)) * float(jacobi_symbol(b_m, p_val))
    ab = (a_m * b_m) % p_val
    if jacobi_symbol(ab, p_val) == -1:
        return 0.0j
    u_root = _sqrt_modp(ab, p_val)
    if u_root is None:
        return 0.0j
    return 2.0 * eps_p * math.sqrt(float(p_val)) * float(jacobi_symbol(a_m, p_val)) * math.cos(
        (4.0 * math.pi * float(u_root)) / float(p_val)
    )


def sympy_verify_salie_identities(primes: Sequence[int] = HYPERBOLIC_PRIMES_R10) -> Dict[str, object]:
    """Verify Weil bound `|K(a, b; p)| <= 2 sqrt(p)`, closed-form Salie, and SymPy identity."""
    def _check_p(p_val: int) -> Tuple[int, int, float]:
        bound = 2.0 * math.sqrt(float(p_val)) + 1e-10
        pairs = tuple(filter(lambda ab: ab[0] < p_val and ab[1] < p_val, ((1, 1), (1, 2), (2, 1), (2, 3), (3, 4), (1, p_val - 1))))
        w_bad = sum(map(lambda ab: 0 if abs(complete_kloosterman_modp(ab[0], ab[1], p_val)) <= bound else 1, pairs))
        errs = tuple(map(lambda ab: abs(complete_salie_modp(ab[0], ab[1], p_val) - closed_form_salie_modp(ab[0], ab[1], p_val)), pairs))
        s_bad = sum(map(lambda e: 0 if e < 1e-9 else 1, errs))
        return (w_bad, s_bad, max(errs) if errs else 0.0)

    res = tuple(map(_check_p, primes))
    sp_viols = 0
    if HAS_SYMPY:
        def _sp_chk(p_val: int) -> int:
            eps_s = sp.Integer(1) if (p_val & 3) == 1 else sp.I
            def _one_ab(ab: Tuple[int, int]) -> int:
                a_v, b_v = ab
                lhs = sum(
                    map(lambda x: sp.Integer(jacobi_symbol(x, p_val)) * sp.exp(2 * sp.I * sp.pi * ((a_v * x + b_v * pow(x, -1, p_val)) % p_val) / p_val), range(1, p_val)),
                    sp.Integer(0),
                )
                u_r = _sqrt_modp(a_v * b_v, p_val)
                rhs = sp.Integer(0) if u_r is None else (
                    2 * eps_s * sp.sqrt(p_val) * sp.Integer(jacobi_symbol(a_v, p_val)) * sp.cos(4 * sp.pi * u_r / p_val)
                )
                return 0 if abs(complex(sp.N(lhs - rhs, 20))) < 1e-12 else 1

            return sum(map(_one_ab, ((1, 1), (1, 2), (2, 3))))

        sp_viols = sum(map(_sp_chk, (5, 7, 11)))
    return {
        "has_sympy": HAS_SYMPY,
        "weil_viols": sum(map(lambda t: t[0], res)),
        "salie_closed_viols": sum(map(lambda t: t[1], res)),
        "sympy_salie_viols": sp_viols,
        "max_salie_err": max(map(lambda t: t[2], res)) if res else 0.0,
    }


@lru_cache(maxsize=8192)
def syracuse_haar_geom_baseline_modp(
    a_val: int, b_val: int, c_val: int, p_val: int, a_map: int = 3, salie_twist: bool = False,
) -> complex:
    """Exact geometric-`v_2` Haar limit of `e((a x_t + b x_{t+1}^{-1}) / p)` (`salie_twist` optional)."""
    if (a_map % p_val) == 0:
        return 0.0j
    inv_a = pow(a_map % p_val, -1, p_val)
    d_p = mult_order_mod_prime(2, p_val)
    denom = float((1 << d_p) - 1)
    rot = _ep(-a_val * c_val * inv_a, p_val)
    a_eff = (a_val * inv_a) % p_val

    def _r_term(r_val: int) -> complex:
        wt = float(1 << (d_p - r_val)) / denom
        p2r = (1 << r_val) % p_val
        b_eff = (b_val * p2r) % p_val
        if salie_twist:
            sgn = float(jacobi_symbol(p2r, p_val))
            return wt * sgn * complete_salie_modp(a_eff, b_eff, p_val) / float(p_val - 1)
        return wt * complete_kloosterman_modp(a_eff, b_eff, p_val) / float(p_val - 1)

    return rot * sum(map(_r_term, range(1, d_p + 1)), 0.0j)


def default_modp_freq_pairs(p_val: int) -> Dict[str, Tuple[Tuple[int, int], ...]]:
    """Return 3 `qr` and 3 `nqr` non-zero frequency pairs stratified by `(a b 3^{-1} / p)`."""
    inv3 = pow(3, -1, p_val)
    all_nz = tuple(product(range(1, p_val), range(1, p_val)))
    qr_all = tuple(filter(lambda ab: jacobi_symbol(ab[0] * ab[1] * inv3, p_val) == 1, all_nz))
    nqr_all = tuple(filter(lambda ab: jacobi_symbol(ab[0] * ab[1] * inv3, p_val) == -1, all_nz))

    def _pick3(pool: Tuple[Tuple[int, int], ...]) -> Tuple[Tuple[int, int], ...]:
        if len(pool) <= 3:
            return pool
        return (pool[0], pool[len(pool) // 2], pool[-1])

    return {"qr": _pick3(qr_all), "nqr": _pick3(nqr_all)}


def _effective_scale(a_f: int, b_f: int, c_rescale: int, p_val: int, salie_twist: bool) -> Tuple[int, int, float, bool]:
    if c_rescale != 1 and (c_rescale % p_val) != 0:
        inv_c = pow(c_rescale % p_val, -1, p_val)
        c_sgn = float(jacobi_symbol(c_rescale % p_val, p_val)) if salie_twist else 1.0
        return ((a_f * inv_c) % p_val, (b_f * (c_rescale % p_val)) % p_val, c_sgn, False)
    return (a_f % p_val, b_f % p_val, 1.0, (c_rescale != 1 and (c_rescale % p_val) == 0))


def _summarise_deltas(deltas: Sequence[complex], zs: Sequence[float], n_inv: int, pole_frac: float, k4_viols: int, p_div_c: bool) -> Dict[str, object]:
    cnt = float(len(deltas)) if deltas else 1.0
    return {
        "mean_abs_excess": sum(map(abs, deltas)) / cnt,
        "max_abs_excess": max(map(abs, deltas)) if deltas else 0.0,
        "mean_re_excess": sum(map(lambda d: d.real, deltas)) / cnt,
        "mean_im_excess": sum(map(lambda d: d.imag, deltas)) / cnt,
        "mean_weil_z": sum(zs) / cnt,
        "n_inv": n_inv,
        "pole_frac": pole_frac,
        "k4_collapse_viols": k4_viols,
        "p_divides_c": p_div_c,
    }


def eval_cross_step_hyperbolic_modp(
    states: Sequence[int],
    a_map: int,
    c_val: int,
    p_val: int,
    freq_pairs: Sequence[Tuple[int, int]],
    salie_twist: bool = False,
    c_rescale: int = 1,
) -> Dict[str, object]:
    """Evaluate `e((a x + b (a_map x + c)^{-1}) / p)` via `Counter` and certify `K4` collapse."""
    if not states or not freq_pairs:
        return _summarise_deltas((), (), 0, 0.0, 0, False)
    bins = Counter(map(lambda x: x % p_val, states))
    n_tot = len(states)
    if (a_map % p_val) == 0:
        if (c_val % p_val) == 0:
            return _summarise_deltas((), (), 0, 1.0, 0, True)
        c_m = c_val % p_val
        inv_c_m = pow(c_m, -1, p_val)
        def _deg_ab(ab: Tuple[int, int]) -> Tuple[complex, float]:
            a_e, b_e, c_sgn, _pd = _effective_scale(ab[0], ab[1], c_rescale, p_val, salie_twist)
            tw = float(jacobi_symbol(c_m, p_val)) if salie_twist else 1.0
            val = c_sgn * tw * _ep(b_e * inv_c_m, p_val) * sum(map(lambda kv: float(kv[1]) * _ep(a_e * kv[0], p_val), bins.items()), 0.0j) / float(n_tot)
            return (val, math.sqrt(float(n_tot)) * abs(val))

        deg_outs = tuple(map(_deg_ab, freq_pairs))
        return _summarise_deltas(
            tuple(map(lambda t: t[0], deg_outs)),
            tuple(map(lambda t: t[1], deg_outs)),
            n_tot, 0.0, 0, False,
        )
    inv_a = pow(a_map % p_val, -1, p_val)
    valid_items = tuple(filter(lambda kv: ((a_map * kv[0] + c_val) % p_val) != 0, bins.items()))
    n_inv = sum(map(lambda kv: kv[1], valid_items))
    pole_frac = float(n_tot - n_inv) / float(n_tot)
    if n_inv == 0:
        return _summarise_deltas((), (), 0, pole_frac, 0, (c_val % p_val) == 0)
    y_bins = tuple(map(lambda kv: (kv[0], (a_map * kv[0] + c_val) % p_val, float(kv[1])), valid_items))
    p_div_c = (c_val % p_val) == 0
    inv_n = 1.0 / float(n_inv)

    def _one_ab(ab: Tuple[int, int]) -> Tuple[complex, float, int]:
        a_e, b_e, c_sgn, _pd = _effective_scale(ab[0], ab[1], c_rescale, p_val, salie_twist)
        def _term_d(xyw: Tuple[int, int, float]) -> complex:
            x_m, y_m, wt = xyw
            tw = float(jacobi_symbol(y_m, p_val)) if salie_twist else 1.0
            return wt * tw * _ep(a_e * x_m + b_e * pow(y_m, -1, p_val), p_val)

        h_dir = sum(map(_term_d, y_bins), 0.0j) * inv_n
        rot = _ep(-a_e * c_val * inv_a, p_val)
        a_k = (a_e * inv_a) % p_val

        def _term_k(xyw: Tuple[int, int, float]) -> complex:
            _x_m, y_m, wt = xyw
            tw = float(jacobi_symbol(y_m, p_val)) if salie_twist else 1.0
            return wt * tw * _ep(a_k * y_m + b_e * pow(y_m, -1, p_val), p_val)

        k_y = sum(map(_term_k, y_bins), 0.0j) * inv_n
        k4_v = 0 if abs(h_dir - rot * k_y) < 1e-9 else 1
        h_al = c_sgn * k_y
        mu_u = (complete_salie_modp(a_k, b_e, p_val) if salie_twist else complete_kloosterman_modp(a_k, b_e, p_val)) / float(p_val - 1)
        if c_rescale != 1 and not p_div_c:
            mu_u = (
                (complete_salie_modp((ab[0] * inv_a) % p_val, ab[1] % p_val, p_val) if salie_twist
                 else complete_kloosterman_modp((ab[0] * inv_a) % p_val, ab[1] % p_val, p_val)) / float(p_val - 1)
            )
        delta = h_al - mu_u
        sig = math.sqrt(max(1e-9, 1.0 - (abs(mu_u) ** 2)))
        z_sc = math.sqrt(float(n_inv)) * abs(delta) / sig
        return (delta, z_sc, k4_v)

    outs = tuple(map(_one_ab, freq_pairs))
    return _summarise_deltas(
        tuple(map(lambda t: t[0], outs)),
        tuple(map(lambda t: t[1], outs)),
        n_inv, pole_frac, sum(map(lambda t: t[2], outs)), p_div_c,
    )


def eval_syracuse_step_hyperbolic_modp(
    odd_pairs: Sequence[Tuple[int, int]],
    a_map: int,
    c_val: int,
    p_val: int,
    freq_pairs: Sequence[Tuple[int, int]],
    salie_twist: bool = False,
    c_rescale: int = 1,
) -> Dict[str, object]:
    """Evaluate Syracuse step-to-step `e((a x_t + b x_{t+1}^{-1}) / p)` vs. geometric-`v_2` Haar limit."""
    if not odd_pairs or not freq_pairs:
        return _summarise_deltas((), (), 0, 0.0, 0, False)
    bins = Counter(map(lambda xy: (xy[0] % p_val, xy[1] % p_val), odd_pairs))
    n_tot = len(odd_pairs)
    valid = tuple(filter(lambda kv: kv[0][1] != 0, bins.items()))
    n_inv = sum(map(lambda kv: kv[1], valid))
    pole_frac = float(n_tot - n_inv) / float(n_tot)
    if n_inv == 0:
        return _summarise_deltas((), (), 0, pole_frac, 0, (c_val % p_val) == 0)
    p_div_c = (c_val % p_val) == 0
    inv_n = 1.0 / float(n_inv)

    def _one_ab(ab: Tuple[int, int]) -> Tuple[complex, float]:
        a_e, b_e, c_sgn, _pd = _effective_scale(ab[0], ab[1], c_rescale, p_val, salie_twist)
        def _term(kvw: Tuple[Tuple[int, int], int]) -> complex:
            (x_m, y_m), wt = kvw
            tw = float(jacobi_symbol(y_m, p_val)) if salie_twist else 1.0
            return float(wt) * tw * _ep(a_e * x_m + b_e * pow(y_m, -1, p_val), p_val)

        h_val = c_sgn * sum(map(_term, valid), 0.0j) * inv_n
        mu_u = syracuse_haar_geom_baseline_modp(a_e, b_e, c_val, p_val, a_map=a_map, salie_twist=salie_twist) * c_sgn
        delta = h_val - mu_u
        sig = math.sqrt(max(1e-9, 1.0 - (abs(mu_u) ** 2)))
        return (delta, math.sqrt(float(n_inv)) * abs(delta) / sig)

    outs = tuple(map(_one_ab, freq_pairs))
    return _summarise_deltas(
        tuple(map(lambda t: t[0], outs)), tuple(map(lambda t: t[1], outs)), n_inv, pole_frac, 0, p_div_c,
    )


def eval_pair_hyperbolic_modp(
    x_vals: Sequence[int],
    y_vals: Sequence[int],
    p_val: int,
    freq_pairs: Sequence[Tuple[int, int]],
    salie_twist: bool = False,
    c_rescale: int = 1,
) -> Dict[str, object]:
    """Evaluate 2-variable `e((a x + b y^{-1}) / p)` via `Counter` against zero independent baseline."""
    if not x_vals or not y_vals or not freq_pairs:
        return _summarise_deltas((), (), 0, 0.0, 0, False)
    bins = Counter(map(lambda xy: (xy[0] % p_val, xy[1] % p_val), zip(x_vals, y_vals)))
    n_tot = min(len(x_vals), len(y_vals))
    valid = tuple(filter(lambda kv: kv[0][1] != 0, bins.items()))
    n_inv = sum(map(lambda kv: kv[1], valid))
    pole_frac = float(n_tot - n_inv) / float(n_tot) if n_tot > 0 else 0.0
    if n_inv == 0:
        return _summarise_deltas((), (), 0, pole_frac, 0, False)
    inv_n = 1.0 / float(n_inv)

    def _one_ab(ab: Tuple[int, int]) -> Tuple[complex, float]:
        a_e, b_e, c_sgn, _pd = _effective_scale(ab[0], ab[1], c_rescale, p_val, salie_twist)
        def _term(kvw: Tuple[Tuple[int, int], int]) -> complex:
            (x_m, y_m), wt = kvw
            tw = float(jacobi_symbol(y_m, p_val)) if salie_twist else 1.0
            return float(wt) * tw * _ep(a_e * x_m + b_e * pow(y_m, -1, p_val), p_val)

        h_val = c_sgn * sum(map(_term, valid), 0.0j) * inv_n
        return (h_val, math.sqrt(float(n_inv)) * abs(h_val))

    outs = tuple(map(_one_ab, freq_pairs))
    return _summarise_deltas(
        tuple(map(lambda t: t[0], outs)), tuple(map(lambda t: t[1], outs)), n_inv, pole_frac, 0, False,
    )


def extract_deep_orbit_states(
    a_val: int, c_val: int, x0: int, max_steps: Optional[int] = None,
) -> Dict[str, object]:
    """Trace positive aperiodic strict-ballot states (supporting any `a_val`) and exact Syracuse pairs."""
    b_bits = max(4, int(x0).bit_length())
    eff_cap = int(max_steps) if max_steps is not None else min(2400, max(120, 21 * b_bits))
    seen = set((int(x0),))

    def _step(acc: Tuple[Tuple[int, ...], int, bool], t_idx: int) -> Tuple[Tuple[int, ...], int, bool]:
        states, m_cur, ok = acc
        if not ok:
            return acc
        cur = states[-1]
        is_odd = cur & 1
        nxt = ((a_val * cur + c_val) >> 1) if is_odd else (cur >> 1)
        m_next = m_cur + is_odd
        if nxt <= 0 or nxt in seen or (a_val ** m_next) <= (1 << (t_idx + 1)):
            return (states, m_cur, False)
        seen.add(nxt)
        return (states + (nxt,), m_next, True)

    sc_states, _m_fin, _ok = reduce(_step, range(eff_cap), ((int(x0),), 0, True))
    odd_states = tuple(filter(lambda s: (s & 1) == 1, sc_states))
    syr_pairs = tuple(zip(odd_states[:-1], odd_states[1:])) if len(odd_states) >= 2 else ()
    syr_viols = sum(
        map(lambda xy: 0 if xy[1] == ((a_val * xy[0] + c_val) >> v2(a_val * xy[0] + c_val)) else 1, syr_pairs)
    )
    lag1_y_pairs = tuple(map(lambda xy: (xy[0], a_val * xy[1] + c_val), syr_pairs))
    return {
        "a_val": a_val, "c_val": c_val, "x0": int(x0), "b_bits": b_bits,
        "horizon_l": max(0, len(sc_states) - 1),
        "shortcut_states": sc_states, "odd_states": odd_states,
        "syr_pairs": syr_pairs, "lag1_y_pairs": lag1_y_pairs,
        "syr_exact_viols": syr_viols,
    }


def sample_matched_orbit_null_modp(
    odd_states: Sequence[int], c_val: int, p_val: int, seed: int, a_map: int = 3,
) -> Dict[str, object]:
    """Generate height-parity-matched `Null R1` and geometric-`v_2` Haar `Null_Haar_Syr`."""
    rng = random.Random(seed)

    def _draw_r1(x_v: int) -> int:
        bl = max(2, x_v.bit_length())
        lo = 1 << (bl - 1)
        return lo + ((rng.randrange(0, max(1, lo >> 1)) << 1) | 1)

    r1_states = tuple(map(_draw_r1, odd_states))
    n_pairs = max(0, len(odd_states) - 1)

    def _draw_v2(_i: int) -> int:
        def _coin(acc: Tuple[int, bool], _k: int) -> Tuple[int, bool]:
            if acc[1]:
                return acc
            return (acc[0] + 1, False) if rng.getrandbits(1) == 0 else (acc[0], True)

        return reduce(_coin, range(24), (1, False))[0]

    def _draw_syr_pair(i: int) -> Tuple[int, int]:
        x_m = rng.randrange(0, p_val)
        v_t = _draw_v2(i)
        y_m = ((a_map * x_m + c_val) * pow(2, -v_t, p_val)) % p_val
        return (x_m, y_m)

    haar_pairs = tuple(map(_draw_syr_pair, range(n_pairs)))
    return {"null_r1_states": r1_states, "null_haar_syr_pairs": haar_pairs}

# APAF Bioinformatics | hyperbolic_modp_ops.py | Approved | 2026-12-22
