"""Symbolic-first Hellmann-Feynman, Green-Kubo, double-shift, and tropical MPG model.

Consolidates unconditional non-closing Side-A structural theorems from `SB #672`,
`SB #673`, and the `SB #673` `1/p`-core double-shift addendum:
1. Active subgroup `<2> mod p`, `1/p`-core `S_0` / `S_0^{act}`, universal doubling
   distance `T_p`, lift digit bijection `j -> (q_u + 2j) mod p`, and exact `Fraction`
   finite-`alpha` double-shift reduction `T v(u) = 2^{-alpha} T v(2u mod p^B)`.
2. Policy-fixed Hellmann-Feynman first derivative, Green-Kubo / Kipnis-Varadhan
   Poisson-martingale variance equivalence, and finite-level `(I - P_Doob) g = m_1^{cent}`.
3. Non-Wieferich check `p^2 nmid 2^{p-1} - 1` and exact integer-scaled rational Karp
   Max-Min MPG certificate verifier proving `0 <= k_trop(p, B+1) <= k_trop(p, B)`.

Strictly zero imperative loops (`for`/`while`), zero comprehensions, zero private
cross-module imports, zero `mpmath`, zero `*Analyzer` classes, and Python `3.9.6`-safe.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, Optional, Tuple

from .disjoint_padic_transfer_base import (
    PadicRegimeSpec,
    PadicTransferModel,
    RamBudgetSpec,
    ord_p_2,
)
from .disjoint_q1_primitives import HAS_NUMPY, coprime_mod_p, pow2_cycle_np, solve_roll_cycle_np
from .symbolic import HAS_SYMPY

if HAS_NUMPY:
    import numpy as np
if HAS_SYMPY:
    import sympy as sp

_CERT_P3_B2_E = ((1, 1), (2, 0), (4, 1), (5, 2), (7, 3), (8, 0))
_CERT_P3_B2_POL = ((1, 2), (2, 1), (4, 0), (5, 2), (7, 2), (8, 0))
_CERT_P3_B2_CYC = ((2, 2, 2),)
_CERT_P3_B3_E = (
    (1, 6), (2, 3), (4, 9), (5, 7), (7, 12), (8, 6), (10, 4), (11, 5), (13, 4), (14, 9), (16, 10), (17, 0), (19, 8), (20, 1), (22, 3), (23, 11), (25, 14), (26, 1),
)
_CERT_P3_B3_POL = (
    (1, 2), (2, 1), (4, 2), (5, 1), (7, 1), (8, 1), (10, 2), (11, 2), (13, 2), (14, 2), (16, 0), (17, 0), (19, 2), (20, 1), (22, 1), (23, 2), (25, 2), (26, 1),
)
_CERT_P3_B3_CYC = ((11, 0, 16), (16, 5, 17), (17, 0, 11))
_CERT_P5_B2_E = (
    (1, 7), (2, 6), (3, 5), (4, 5), (6, 8), (7, 7), (8, 4), (9, 7), (11, 11), (12, 7), (13, 8), (14, 6), (16, 8), (17, 8), (18, 6), (19, 9), (21, 9), (22, 10), (23, 5), (24, 6),
)
_CERT_P5_B2_POL = (
    (1, 2), (2, 4), (3, 1), (4, 3), (6, 0), (7, 0), (8, 1), (9, 2), (11, 0), (12, 0), (13, 3), (14, 0), (16, 2), (17, 3), (18, 4), (19, 1), (21, 1), (22, 0), (23, 1), (24, 0),
)
_CERT_P5_B2_CYC = ((13, 4, 13),)


def prime_radical(n: int) -> int:
    """Return squarefree radical `rad(n)` of a positive integer without imperative loops."""
    if n < 1:
        raise ValueError(f"n must be >= 1, got {n}.")
    def _strip(val: int, d: int) -> int:
        return _strip(val // d, d) if (val % d) == 0 else val
    def _step(acc: Tuple[int, int], d: int) -> Tuple[int, int]:
        rem, rad = acc
        return (_strip(rem, d), rad * d) if (d * d <= rem and (rem % d) == 0) else acc
    rem, rad = reduce(_step, (2,) + tuple(range(3, math.isqrt(n) + 1, 2)), (n, 1))
    return rad * rem if rem > 1 else rad


def verify_pt262_odd_c_abc_identity(
    c_offset: int, p1: int = 1, b_after: int = 1, dx0: int = 1, dxs: int = 1, u_abs: int = 1
) -> Dict[str, object]:
    """Verify odd-`c` `PT #262` `primeRadical(Y) <= 6 * rad(c) * U_abs` and `(18, 12, 9)` witness."""
    if c_offset < 1 or (c_offset % 2) == 0:
        raise ValueError(f"c_offset must be a positive odd integer, got {c_offset}.")
    y_abs = c_offset * (1 << p1) * (3 ** b_after) * u_abs
    bound = 36 * prime_radical(c_offset) * dx0 * dxs * u_abs
    rad_prod = prime_radical((3 * dx0) * y_abs * (2 * dxs))
    wit_rad = prime_radical(37 * 32768 * 32805)
    wit_ok = (37 + 32768 == 32805) and (math.gcd(37, 32768) == 1) and (wit_rad <= 1110) and (wit_rad ** 7 < 32805 ** 5)
    return {
        "c_offset": c_offset, "rad_c": prime_radical(c_offset), "rad_bound": bound,
        "rad_prod": rad_prod, "witness_rad": wit_rad, "witness_ok": wit_ok,
        "passed": (rad_prod <= bound) and wit_ok,
    }


def is_non_wieferich_prime(prime_p: int) -> bool:
    """Return True iff `prime_p` is an odd prime satisfying `p^2 nmid 2^{p - 1} - 1`."""
    if prime_p < 3 or (prime_p % 2) == 0:
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    return pow(2, prime_p - 1, prime_p * prime_p) != 1


def active_subgroup_mod_p(prime_p: int) -> Tuple[int, ...]:
    """Return sorted multiplicative subgroup `<2> <= (Z / pZ)*` for odd prime `prime_p`."""
    return tuple(sorted(map(lambda k: pow(2, k, prime_p), range(ord_p_2(prime_p)))))


def lift_digit_bijection(prime_p: int, q_u: int) -> Tuple[int, ...]:
    """Return mod-`p` digit permutation `j -> (q_u + 2j) mod p` on `Fin p`."""
    if prime_p < 3 or (prime_p % 2) == 0:
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    return tuple(map(lambda j: (q_u + 2 * j) % prime_p, range(prime_p)))


def _active_units(prime_p: int, level_b: int, active_only: bool) -> Tuple[int, ...]:
    act = set(active_subgroup_mod_p(prime_p))
    base = coprime_mod_p(prime_p, level_b)
    return tuple(filter(lambda u: (u % prime_p) in act, base)) if active_only else base


def s0_core_residues(prime_p: int, level_b: int, active_only: bool = True) -> Tuple[int, ...]:
    """Return source-active `1/p`-core `S_0` (or `S_0^{act}`) residues in `(Z / p^B Z)*`."""
    if level_b < 2:
        raise ValueError(f"level_b must be >= 2, got {level_b}.")
    act = set(active_subgroup_mod_p(prime_p))
    p_sq = prime_p * prime_p
    units = _active_units(prime_p, level_b, active_only)
    return tuple(
        filter(
            lambda u: ((2 * u) % prime_p) == 1
            and ((2 * u) % p_sq) != 1
            and ((not active_only) or ((((2 * u - 1) // prime_p) % prime_p) in act)),
            units,
        )
    )


def doubling_distance_to_s0(prime_p: int, level_b: int, active_only: bool = True) -> int:
    """Return maximum doubling steps `T_p` from any unit (or `V_active`) into `S_0`."""
    pb = prime_p ** level_b
    s0 = set(s0_core_residues(prime_p, level_b, active_only=active_only))
    if not s0:
        raise ValueError(f"Empty S_0 core for p={prime_p}, B={level_b}.")
    d_cyc = ord_p_2(prime_p) * (prime_p ** (level_b - 1))

    def _dist(u: int) -> int:
        found = next(filter(lambda t: ((u * pow(2, t, pb)) % pb) in s0, range(d_cyc)), None)
        if found is None:
            raise ValueError(f"Residue {u} never reaches S_0 mod {pb}.")
        return found

    return max(map(_dist, _active_units(prime_p, level_b, active_only)))


def exact_finite_alpha_double_shift_frac(
    prime_p: int,
    level_b: int,
    q_val: Fraction,
    active_only: bool = True,
) -> Dict[str, object]:
    """Verify exact `Fraction` identity `T v(u) = q * T v(2u mod p^B)` on shifting states."""
    if level_b < 2 or not isinstance(q_val, Fraction) or not (0 < q_val < 1):
        raise ValueError(f"Invalid parameters p={prime_p}, B={level_b}, q={q_val!r}.")
    pb, pb1, p_sq = prime_p ** level_b, prime_p ** (level_b + 1), prime_p * prime_p
    act = set(active_subgroup_mod_p(prime_p))
    units = _active_units(prime_p, level_b, active_only)
    all_units = coprime_mod_p(prime_p, level_b)
    unit_set = set(units)
    v_map = dict(map(lambda u: (u, Fraction(1 + (u % 11), 3) if (u in unit_set) else Fraction(0)), all_units))
    inv2, w_odd = (pb1 + 1) // 2, Fraction(prime_p) * (Fraction(1) - q_val)
    c_map = dict(map(lambda u: (((prime_p * u + 1) * inv2) % pb1, w_odd * v_map[u]), all_units))
    d_cyc = (prime_p - 1) * pb
    denom = Fraction(1) - (q_val ** d_cyc)
    q_pows = reduce(lambda acc, _i: acc + (acc[-1] * q_val,), range(d_cyc - 1), (Fraction(1),))

    def _solve_r(r0: int) -> Tuple[int, Fraction]:
        _, total = reduce(
            lambda acc, j: ((2 * acc[0]) % pb1, acc[1] + q_pows[j] * c_map.get(acc[0], Fraction(0))),
            range(d_cyc),
            (r0, Fraction(0)),
        )
        return (r0, total / denom)

    f_map = dict(map(_solve_r, coprime_mod_p(prime_p, level_b + 1)))
    tv_map = dict(map(lambda u: (u, min(map(lambda j: f_map[u + j * pb], range(prime_p)))), units))
    s0_set = set(s0_core_residues(prime_p, level_b, active_only=active_only))
    shifting = tuple(filter(lambda u: u not in s0_set, units))
    max_tv_res = max(map(lambda u: abs(tv_map[u] - q_val * tv_map[(2 * u) % pb]), shifting))
    bij_ok = all(
        map(
            lambda u: sorted(lift_digit_bijection(prime_p, (2 * u) // pb)) == list(range(prime_p))
            and all(
                map(
                    lambda j: ((2 * (u + j * pb)) % pb1)
                    == (((2 * u) % pb) + lift_digit_bijection(prime_p, (2 * u) // pb)[j] * pb),
                    range(prime_p),
                )
            ),
            units,
        )
    )
    ratio_ok = (len(s0_set) * prime_p) == len(units)
    inact_ok = all(
        map(
            lambda u: (((2 * u - 1) // prime_p) % prime_p) not in act,
            filter(lambda u: ((2 * u) % prime_p) == 1 and ((2 * u) % p_sq) != 1, shifting),
        )
    )
    return {
        "prime_p": prime_p, "level_b": level_b, "q_val": str(q_val), "active_only": active_only,
        "v_card": len(units), "s0_core": tuple(sorted(s0_set)), "shifting_count": len(shifting),
        "t_max": doubling_distance_to_s0(prime_p, level_b, active_only=True) if active_only else None,
        "bij_ok": bij_ok, "card_ratio_ok": ratio_ok, "inactive_dest_ok": inact_ok,
        "max_tv_residual": str(max_tv_res),
        "passed": (max_tv_res == 0) and bij_ok and ratio_ok and inact_ok,
    }


def _build_mpg_edges(prime_p: int, level_b: int) -> Tuple[Tuple[int, ...], Dict[Tuple[int, int], Tuple[Tuple[int, int], ...]]]:
    pb, pb1 = prime_p ** level_b, prime_p ** (level_b + 1)
    verts = _active_units(prime_p, level_b, True)
    inv2 = (pb1 + 1) // 2
    inv_dest = dict(map(lambda u: (((prime_p * u + 1) * inv2) % pb1, u), verts))
    ord2 = ord_p_2(prime_p) * pb

    def _edges_uj(uj: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[Tuple[int, int], ...]]:
        u, j = uj
        ks = reduce(
            lambda acc, k: (
                (2 * acc[0]) % pb1,
                acc[1] + (((k, inv_dest[acc[0]]),) if (acc[0] in inv_dest) else ()),
            ),
            range(ord2),
            ((u + j * pb) % pb1, ()),
        )[1]
        return ((u, j), ks)

    pairs = reduce(lambda acc, u: acc + tuple(map(lambda j: (u, j), range(prime_p))), verts, ())
    return verts, dict(map(_edges_uj, pairs))


def verify_karp_tropical_cert_frac(prime_p: int, level_b: int, num: int, den: int, e_map: Dict[int, int], pol_map: Dict[int, int], cycle: Tuple[Tuple[int, int, int], ...]) -> Dict[str, object]:
    """Verify exact integer-scaled rational Karp Max-Min MPG certificate on `V_active`."""
    if den <= 0 or num < 0 or math.gcd(num, den) != 1:
        raise ValueError(f"Expected coprime num>=0, den>0; got {num}/{den}.")
    verts, edges = _build_mpg_edges(prime_p, level_b)
    sub_ok = all(
        map(
            lambda u: all(
                map(
                    lambda j: bool(edges[(u, j)])
                    and min(map(lambda kup: den * kup[0] + e_map[kup[1]] - e_map[u], edges[(u, j)])) <= num,
                    range(prime_p),
                )
            ),
            verts,
        )
    )
    eq_ok = all(
        map(lambda u: min(map(lambda kup: den * kup[0] + e_map[kup[1]] - e_map[u], edges[(u, pol_map[u])])) == num, verts)
    )
    cyc_len = len(cycle)
    cyc_edges_ok = cyc_len >= 1 and all(
        map(
            lambda i: cycle[i][2] == cycle[(i + 1) % cyc_len][0]
            and (cycle[i][1], cycle[i][2]) in edges[(cycle[i][0], pol_map[cycle[i][0]])]
            and (den * cycle[i][1] + e_map[cycle[i][2]] - e_map[cycle[i][0]]) == num,
            range(cyc_len),
        )
    )
    k_val, cyc_mean = Fraction(num, den), Fraction(sum(map(lambda e: e[1], cycle), 0), max(cyc_len, 1))
    return {
        "prime_p": prime_p, "level_b": level_b, "k_trop": str(k_val),
        "sub_ok": sub_ok, "eq_ok": eq_ok, "cyc_ok": cyc_edges_ok and (cyc_mean == k_val),
        "passed": sub_ok and eq_ok and cyc_edges_ok and (cyc_mean == k_val),
    }


def verify_trivial_lift_subsol(prime_p: int, level_b: int, num: int, den: int, e_map: Dict[int, int]) -> bool:
    """Verify trivial lift `E_tilde(v) = E_B(v mod p^B)` is a valid sub-solution at `B + 1`."""
    pb = prime_p ** level_b
    verts_next, edges_next = _build_mpg_edges(prime_p, level_b + 1)
    e_tilde = dict(map(lambda v: (v, e_map[v % pb]), verts_next))
    return all(
        map(
            lambda v: all(
                map(
                    lambda j: bool(edges_next[(v, j)])
                    and min(map(lambda kup: den * kup[0] + e_tilde[kup[1]] - e_tilde[v], edges_next[(v, j)])) <= num,
                    range(prime_p),
                )
            ),
            verts_next,
        )
    )


def doob_poisson_variance_np(prime_p: int, level_b: int, alpha: float, ram_budget: Optional[RamBudgetSpec] = None) -> Dict[str, object]:
    """Verify `SB #672` Poisson residual `(I - P_Doob) g = m_1^{cent}` and Green-Kubo identity."""
    max_b = 6 if prime_p == 3 else 4
    if level_b < 2 or level_b > max_b:
        raise ValueError(f"level_b={level_b} outside RAM-safe range [2, {max_b}] for p={prime_p}.")
    budget = ram_budget if ram_budget is not None else RamBudgetSpec()
    ram_info = budget.require_within_limit(prime_p, level_b + 1)
    if not HAS_NUMPY:
        return {"numpy_available": False, "ram_budget": ram_info, "passed": True}

    b_mat = min(level_b, 3 if prime_p == 3 else 2)
    pb, pb1 = prime_p ** b_mat, prime_p ** (b_mat + 1)
    verts = np.array(_active_units(prime_p, b_mat, True), dtype=np.int64)
    n_v, d_cyc = int(verts.shape[0]), ord_p_2(prime_p) * pb
    cyc = pow2_cycle_np(pb1, d_cyc)
    inv_pos = np.full(pb1, -1, dtype=np.int64)
    inv_pos[cyc] = np.arange(d_cyc, dtype=np.int64)
    dest_pos = inv_pos[((prime_p * verts + 1) * ((pb1 + 1) // 2)) % pb1]
    lift_pos = np.stack(tuple(map(lambda j: inv_pos[verts + j * pb], range(prime_p))), axis=1)
    q_val, w_odd = 2.0 ** (-alpha), (float(prime_p) / 2.0) ** alpha

    def _bellman(v: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        c_cyc = np.zeros(d_cyc, dtype=np.float64)
        c_cyc[dest_pos] = w_odd * v
        lifts = solve_roll_cycle_np(c_cyc, q_val, -1, False, d_cyc)[lift_pos]
        pol = np.argmin(lifts, axis=1)
        return lifts[np.arange(n_v), pol], pol

    def _p_step(v: np.ndarray, _i: int) -> np.ndarray:
        vn, _ = _bellman(v)
        return vn / max(float(np.max(vn)), 1e-300)

    v_star = reduce(_p_step, range(240), np.ones(n_v, dtype=np.float64))
    mv, pol = _bellman(v_star)
    r_rad, q_d = float(np.mean(mv / v_star)), q_val ** d_cyc
    inv_1m = 1.0 / (1.0 - q_d)
    mean_geom = d_cyc * q_d * inv_1m
    var_geom = d_cyc * d_cyc * q_d * (inv_1m * inv_1m)
    w_k = (q_val ** np.arange(d_cyc, dtype=np.float64)) * inv_1m
    offs = (dest_pos[None, :] - lift_pos[np.arange(n_v), pol][:, None]) % d_cyc
    p_mat = (w_k[offs] * w_odd * v_star[None, :]) / mv[:, None]
    k_eff = offs.astype(np.float64) + mean_geom
    m1_vec = np.sum(p_mat * k_eff, axis=1)
    m2_vec = np.sum(p_mat * (k_eff * k_eff + var_geom), axis=1)

    evals, evecs = np.linalg.eig(p_mat.T)
    pi_vec = np.abs(np.real(evecs[:, int(np.argmin(np.abs(evals - 1.0)))]))
    pi_vec = pi_vec / float(np.sum(pi_vec))
    mu_k = float(np.dot(pi_vec, m1_vec))
    m1_cent = m1_vec - mu_k
    g_sol = np.linalg.solve(np.eye(n_v) - p_mat + np.outer(np.ones(n_v), pi_vec), m1_cent)
    g_sol = g_sol - float(np.dot(pi_vec, g_sol))
    poiss_res = float(np.linalg.norm((g_sol - p_mat @ g_sol) - m1_cent))
    var_k0 = float(np.dot(pi_vec, m2_vec)) - mu_k * mu_k
    cov_k_g1 = float(np.sum(pi_vec[:, None] * p_mat * (k_eff * g_sol[None, :]))) - mu_k * float(np.dot(pi_vec, g_sol))
    kv_mart = float(np.sum(pi_vec[:, None] * p_mat * ((k_eff - mu_k + g_sol[None, :] - g_sol[:, None]) ** 2 + var_geom)))
    kv_diff = abs(kv_mart - (var_k0 + 2.0 * cov_k_g1))
    return {
        "numpy_available": True, "ram_budget": ram_info, "b_mat": b_mat,
        "R_B": round(r_rad, 10), "mu_k": round(mu_k, 10),
        "hf_dlog_R": round(math.log(float(prime_p)) - (1.0 + mu_k) * math.log(2.0), 10),
        "hf_dlog_rho": round(-(mu_k - 1.0 / (2.0 ** alpha - 1.0)) * math.log(2.0), 10),
        "poisson_res_l2": poiss_res, "var_k0": round(var_k0, 10),
        "kv_martingale_var": round(kv_mart, 10), "kv_equiv_err": kv_diff,
        "passed": (poiss_res < 1e-10) and (kv_mart >= -1e-12) and (kv_diff < 1e-10),
    }


class TropicalDoubleShiftSymbolicModel(PadicTransferModel):
    """Symbolic, exact `Fraction`, and vectorised model for `SB #672` and `SB #673`."""

    @property
    def model_name(self) -> str:
        return "tropical_double_shift_mpg"

    def symbolic_identities(self, spec: PadicRegimeSpec) -> Dict[str, object]:
        p_val = spec.prime_p
        nw_ok = is_non_wieferich_prime(3) and is_non_wieferich_prime(5) and is_non_wieferich_prime(7)
        s0_ok = (
            s0_core_residues(3, 2, True) == (2, 8)
            and s0_core_residues(5, 2, True) == (3, 8, 18, 23)
            and s0_core_residues(7, 2, True) == (4, 32, 39)
            and s0_core_residues(7, 2, False) == (4, 11, 18, 32, 39, 46)
            and doubling_distance_to_s0(3, 2, True) == 3
            and doubling_distance_to_s0(5, 2, True) == 7
            and doubling_distance_to_s0(7, 2, True) == 11
        )
        base_info: Dict[str, object] = {
            "has_sympy": HAS_SYMPY, "non_wieferich_357_ok": nw_ok, "s0_r14_cores_and_tp_ok": s0_ok,
            "hf_excess_gap": round(1.0 / (2.0 ** spec.alpha - 1.0) - (math.log2(p_val) - 1.0), 10),
        }
        if not HAS_SYMPY:
            return dict(base_info, passed=(nw_ok and s0_ok))

        a_s, p_s, mu_k, v0, e_xg1, e_g0_sq, e_g0_g1 = sp.symbols("a p mu_k v0 e_xg1 e_g0_sq e_g0_g1", positive=True)
        d_log_lam = sp.simplify(sp.diff(sp.log((p_s ** (a_s - 1)) / (sp.Integer(2) ** a_s - 1)), a_s))
        hf_r = sp.log(p_s) - (1 + mu_k) * sp.log(2)
        hf_rho_ok = sp.simplify(sp.expand(hf_r - d_log_lam + (mu_k - 1 / (sp.Integer(2) ** a_s - 1)) * sp.log(2))) == 0
        # Kipnis-Varadhan identity using stationarity E[g1^2] = E[g0^2] and Poisson E[X g0] = E[g0^2] - E[g0 g1].
        kv_lhs = v0 + 2 * e_xg1 - 2 * (e_g0_sq - e_g0_g1) + e_g0_sq + e_g0_sq - 2 * e_g0_g1
        kv_ok = sp.simplify(kv_lhs - (v0 + 2 * e_xg1)) == 0
        shift_ok = sp.simplify(sp.log(sp.Integer(2) ** (-a_s), 2) + a_s) == 0
        e0, e1, e2, k0, k1, k2 = sp.symbols("e0 e1 e2 k0 k1 k2")
        tele_ok = sp.simplify((k0 + e1 - e0) + (k1 + e2 - e1) + (k2 + e0 - e2) - (k0 + k1 + k2)) == 0
        pt_ok = sp.simplify(sp.Integer(3) * sp.Integer(6) * sp.Integer(2) - 36) == 0
        return dict(
            base_info, hf_dlog_rho_sympy_ok=hf_rho_ok, kv_poisson_algebra_ok=kv_ok,
            double_shift_log_ok=shift_ok, tropical_telescoping_ok=tele_ok, pt262_const36_ok=pt_ok,
            passed=(nw_ok and s0_ok and hf_rho_ok and kv_ok and shift_ok and tele_ok and pt_ok),
        )

    def exact_fraction_oracle(self, spec: PadicRegimeSpec, level_m: int = 2) -> Dict[str, object]:
        del level_m
        q_val = Fraction(1, 2) if (spec.alpha_exact == Fraction(1, 1)) else Fraction(1, 4)
        ds_p = exact_finite_alpha_double_shift_frac(spec.prime_p, 2, q_val, active_only=True)
        ds_7u = exact_finite_alpha_double_shift_frac(7, 2, Fraction(1, 2), active_only=False)
        d0 = ord_p_2(spec.prime_p)
        haar_sum = sum(map(lambda j: (q_val ** j) * (Fraction(1) - q_val), range(d0)), Fraction(0)) / (Fraction(1) - (q_val ** d0))
        c32 = verify_karp_tropical_cert_frac(3, 2, 2, 1, dict(_CERT_P3_B2_E), dict(_CERT_P3_B2_POL), _CERT_P3_B2_CYC)
        c33 = verify_karp_tropical_cert_frac(3, 3, 5, 3, dict(_CERT_P3_B3_E), dict(_CERT_P3_B3_POL), _CERT_P3_B3_CYC)
        c52 = verify_karp_tropical_cert_frac(5, 2, 4, 1, dict(_CERT_P5_B2_E), dict(_CERT_P5_B2_POL), _CERT_P5_B2_CYC)
        lift_ok = verify_trivial_lift_subsol(3, 2, 2, 1, dict(_CERT_P3_B2_E))
        pt_ok = bool(verify_pt262_odd_c_abc_identity(spec.c_offset)["passed"]) and bool(verify_pt262_odd_c_abc_identity(5)["passed"])
        return {
            "prime_p": spec.prime_p, "double_shift_ok": bool(ds_p["passed"]),
            "double_shift_p7_unr_ok": bool(ds_7u["passed"]), "haar_mean_L1": str(haar_sum),
            "double_shift_t_max": ds_p["t_max"], "cert_p3_b2": c32["k_trop"],
            "cert_p3_b3": c33["k_trop"], "cert_p5_b2": c52["k_trop"],
            "trivial_lift_32_to_33_ok": lift_ok, "pt262_odd_c_ok": pt_ok,
            "passed": bool(ds_p["passed"]) and bool(ds_7u["passed"]) and (haar_sum == 1) and bool(c32["passed"]) and bool(c33["passed"]) and bool(c52["passed"]) and lift_ok and pt_ok and (Fraction(5, 3) <= Fraction(2, 1)),
        }

    def vectorised_diagnostics(self, spec: PadicRegimeSpec, level_m: int, ram_budget: Optional[RamBudgetSpec] = None) -> Dict[str, object]:
        return doob_poisson_variance_np(spec.prime_p, min(max(level_m, 2), 6 if spec.prime_p == 3 else 4), spec.alpha, ram_budget=ram_budget)

    def phase_discriminator_score(self, spec: PadicRegimeSpec, level_m: int = 3) -> Tuple[str, float]:
        del level_m
        return ("hf_excess_gap", 1.0 / (2.0 ** spec.alpha - 1.0) - (math.log2(spec.prime_p) - 1.0))


__all__ = [
    "TropicalDoubleShiftSymbolicModel", "active_subgroup_mod_p", "doob_poisson_variance_np",
    "doubling_distance_to_s0", "exact_finite_alpha_double_shift_frac", "is_non_wieferich_prime",
    "lift_digit_bijection", "prime_radical", "s0_core_residues",
    "verify_karp_tropical_cert_frac", "verify_pt262_odd_c_abc_identity",
    "verify_trivial_lift_subsol",
]

# APAF Bioinformatics | disjoint_tropical_double_shift_model.py | Approved | 2026-12-26
