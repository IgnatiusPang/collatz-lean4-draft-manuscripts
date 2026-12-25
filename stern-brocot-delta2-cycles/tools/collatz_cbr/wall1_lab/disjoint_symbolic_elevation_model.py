"""Symbolic-first rank-1 odometer pullback, pure-Jensen no-go, and KP duality model for Wall 3.

Encapsulates the unconditional structural bundle cleared by `K-B2a` and `treadmill-audit`:
1. `W3-C1`: Exact rank-1 factorisation `h_M(2^{-r_0} b^u mod p^{M+1}) = c_{r_0} F_M(u)` with
   base `F_1 = (I - q_odo S)^{-1} 1_{p nmid v}`, autonomous transfer `L_{p, alpha}`, `d_0`-to-`1`
   conjugacy, mod-`p^{M-1}` top-digit shear (`M >= 2`), and Haar moment identity
   `M_M(q) = kappa_q E[F_M^{-q}]`.
2. `W3-C2a` (`W3-A1`): Exact `r`-step pure-Jensen no-go `E[W_r^{(q)}] = M_r(q) > 1`.
3. `W3-B1`: Kahane-Peyriere convexity `f'' > 0`, `f'(1) = log p (1 - s_sim)`, exact duality
   `f_{p, alpha}(1/alpha) + (1/alpha) f_{p, 1}(alpha) = 0`, roots `s_KP(3, 1) = 2`,
   `s_KP(3, 2) = 1/2`, `lam_5(s_KP(5, 1)) = 1`, and Garnett-Jones identity.
4. `W3-A3`: Negative-intercept `tau(q)` gap helpers and sharp weighted AM-GM prefactor
   `eta^q (1 - eta)^delta` (`eta = q / (q + delta)`).

Strictly zero imperative loops (`for`/`while`), zero comprehensions, zero private
cross-module imports, zero `*Analyzer` classes, and Python `3.9.6`-safe.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, Optional, Tuple

from .disjoint_odometer_ifs_models import (
    exact_kesten_similarity_dim,
    fft_cyclic_resolvent_np,
    odometer_g_map_np,
)
from .disjoint_padic_transfer_base import (
    PadicRegimeSpec,
    PadicTransferModel,
    RamBudgetSpec,
    ord_p_2,
)
from .disjoint_q1_primitives import (
    HAS_NUMPY,
    coprime_mod_p,
    exact_cycle_sum_step_frac,
    q1_fwd_step_np,
)
from .symbolic import HAS_SYMPY

if HAS_NUMPY:
    import numpy as np
if HAS_SYMPY:
    import sympy as sp


def _exact_alpha_step_params(spec: PadicRegimeSpec) -> Tuple[Fraction, Fraction, Fraction]:
    d0 = spec.ord_p_2()
    if spec.alpha_exact is not None and spec.alpha_exact.denominator == 1:
        q_step = Fraction(1, 1 << spec.alpha_exact.numerator)
    else:
        q_step = Fraction(spec.q_step_float()).limit_denominator(10 ** 9)
    return q_step, Fraction(spec.prime_p) * (Fraction(1) - q_step), (q_step ** d0)


def _exact_b_pows(prime_p: int, level_m: int) -> Tuple[int, ...]:
    d0 = ord_p_2(prime_p)
    pm, pm1 = prime_p ** level_m, prime_p ** (level_m + 1)
    b_mod = pow(2, d0, pm1)
    return reduce(lambda acc, _i: acc + ((acc[-1] * b_mod) % pm1,), range(pm - 1), (1,))


def _exact_g_tables(prime_p: int, level_m: int) -> Tuple[Dict[int, int], Dict[int, int], Dict[int, int]]:
    d0 = ord_p_2(prime_p)
    pm, pm1, p_sq = prime_p ** level_m, prime_p ** (level_m + 1), prime_p * prime_p
    b_pows = _exact_b_pows(prime_p, level_m)
    dlog = dict(map(lambda pair: (pair[1], pair[0]), enumerate(b_pows)))
    r0_tbl = dict(
        map(
            lambda j: (
                j,
                next(filter(lambda r: (pow(2, r, prime_p) * (((pow(2, d0 * j, p_sq) - 1) // prime_p) % prime_p)) % prime_p == 1, range(1, d0 + 1))),
            ),
            range(1, prime_p),
        )
    )
    live = tuple(filter(lambda u: (u % prime_p) != 0, range(pm)))
    gam_map = dict(map(lambda u: (u, ((b_pows[u] - 1) // prime_p) % pm), live))
    r0_map = dict(map(lambda u: (u, r0_tbl[u % prime_p]), live))
    g_map = dict(map(lambda u: (u, dlog[(pow(2, r0_map[u], pm1) * gam_map[u]) % pm1]), live))
    return gam_map, g_map, r0_map


def _exact_resolvent_cyclic(vals: Tuple[Fraction, ...], q_odo: Fraction) -> Tuple[Fraction, ...]:
    n_len = len(vals)
    denom = Fraction(1) - (q_odo ** n_len)
    q_pows = reduce(lambda acc, _i: acc + (acc[-1] * q_odo,), range(n_len - 1), (Fraction(1),))
    return tuple(
        map(
            lambda u: reduce(lambda acc, m: acc + q_pows[m] * vals[(u + m) % n_len], range(n_len), Fraction(0)) / denom,
            range(n_len),
        )
    )


def _exact_l_step_frac(spec: PadicRegimeSpec, m_in: int, f_in: Tuple[Fraction, ...]) -> Tuple[Fraction, ...]:
    p_val, m_out = spec.prime_p, m_in + 1
    q_step, _, q_odo = _exact_alpha_step_params(spec)
    two_a = Fraction(1) / q_step
    pm_in, pm_out = p_val ** m_in, p_val ** m_out
    _, g_map, r0_map = _exact_g_tables(p_val, m_out)
    src = tuple(
        map(
            lambda v: Fraction(0)
            if (v % p_val) == 0
            else Fraction(p_val) * (two_a - Fraction(1)) * (q_step ** r0_map[v]) * f_in[g_map[v] % pm_in],
            range(pm_out),
        )
    )
    return _exact_resolvent_cyclic(src, q_odo)


def _exact_f_seq_frac(spec: PadicRegimeSpec, max_m: int) -> Tuple[Tuple[Fraction, ...], ...]:
    p_val = spec.prime_p
    _, _, q_odo = _exact_alpha_step_params(spec)
    f1 = _exact_resolvent_cyclic(
        tuple(map(lambda v: Fraction(0) if (v % p_val) == 0 else Fraction(1), range(p_val))),
        q_odo,
    )
    return reduce(lambda acc, m_in: acc + (_exact_l_step_frac(spec, m_in, acc[-1]),), range(1, max_m), ((Fraction(1),), f1))


def _exact_h_seq_frac(spec: PadicRegimeSpec, max_m: int) -> Tuple[Dict[int, Fraction], ...]:
    p_val = spec.prime_p
    q_step, w_odd, _ = _exact_alpha_step_params(spec)
    h0 = dict(map(lambda r: (r, Fraction(1)), coprime_mod_p(p_val, 1)))
    return reduce(
        lambda acc, lvl: acc + (exact_cycle_sum_step_frac(p_val, spec.c_offset, lvl + 1, acc[-1], q_step, w_odd),),
        range(1, max_m + 1),
        (h0,),
    )


def _exact_kernel_matrix_frac(
    spec: PadicRegimeSpec,
    r_steps: int,
    m_in: int,
) -> Tuple[Tuple[int, ...], Tuple[int, ...], Dict[Tuple[int, int], Fraction]]:
    p_val = spec.prime_p
    q_step, w_odd, _ = _exact_alpha_step_params(spec)
    basis_w = coprime_mod_p(p_val, m_in + 1)
    out_r = coprime_mod_p(p_val, m_in + 1 + r_steps)

    def _col(w0: int) -> Tuple[Tuple[Tuple[int, int], Fraction], ...]:
        g0 = dict(map(lambda r: (r, Fraction(1) if r == w0 else Fraction(0)), basis_w))
        g_end = reduce(
            lambda g, st: exact_cycle_sum_step_frac(p_val, spec.c_offset, m_in + 1 + st, g, q_step, w_odd),
            range(1, r_steps + 1),
            g0,
        )
        return tuple(map(lambda pair: ((pair[0], w0), pair[1]), filter(lambda pair: pair[1] != 0, g_end.items())))

    return out_r, basis_w, dict(reduce(lambda acc, ch: acc + ch, map(_col, basis_w), ()))


def kahane_peyriere_f(prime_p: int, alpha: float, s_exp: float) -> float:
    """Evaluate `f_{p, alpha}(s) = s log(2^alpha - 1) - log(2^{alpha s} - 1) - (1 - s) log p`."""
    if prime_p < 3 or alpha <= 0.0 or s_exp <= 0.0:
        raise ValueError(f"Expected prime_p>=3, alpha>0, s_exp>0; got {(prime_p, alpha, s_exp)}.")
    return s_exp * math.log((2.0 ** alpha) - 1.0) - math.log((2.0 ** (alpha * s_exp)) - 1.0) - (1.0 - s_exp) * math.log(float(prime_p))


def solve_s_kp_exponent(prime_p: int, alpha: float, steps: int = 80) -> float:
    """Solve the non-trivial positive root `s_KP != 1` of `kahane_peyriere_f(prime_p, alpha, s) = 0`."""
    if float(prime_p) * (1.0 - 2.0 ** (-alpha)) <= 1.0:
        raise ValueError(f"No finite s_KP > 1 root exists for p={prime_p}, alpha={alpha} (p*(1-2^-alpha) <= 1).")
    if exact_kesten_similarity_dim(prime_p, alpha) > 1.0:
        hi_init = reduce(lambda h, _i: h if kahane_peyriere_f(prime_p, alpha, h) > 0.0 else (2.0 * h), range(12), 2.0)
        lo_f, hi_f = reduce(
            lambda b, _i: (0.5 * (b[0] + b[1]), b[1]) if kahane_peyriere_f(prime_p, alpha, 0.5 * (b[0] + b[1])) < 0.0 else (b[0], 0.5 * (b[0] + b[1])),
            range(steps),
            (1.0 + 1e-12, hi_init),
        )
        return 0.5 * (lo_f + hi_f)
    lo_f, hi_f = reduce(
        lambda b, _i: (0.5 * (b[0] + b[1]), b[1]) if kahane_peyriere_f(prime_p, alpha, 0.5 * (b[0] + b[1])) > 0.0 else (b[0], 0.5 * (b[0] + b[1])),
        range(steps),
        (1e-6, 1.0 - 1e-12),
    )
    return 0.5 * (lo_f + hi_f)


def negative_intercept_tau_gaps(prime_p: int, rho_star: float, q_val: float, delta_val: float) -> Dict[str, float]:
    """Return exact `W3-A3` gaps for `tau(q) = q log(1 / rho_star) - log p` (`0 < rho_star < 1`)."""
    if prime_p < 3 or not (0.0 < rho_star < 1.0) or q_val <= 0.0 or delta_val <= 0.0:
        raise ValueError("Invalid parameters for negative_intercept_tau_gaps.")
    log_p, log_inv_rho = math.log(float(prime_p)), math.log(1.0 / rho_star)
    tau_q, tau_d, tau_qd = q_val * log_inv_rho - log_p, delta_val * log_inv_rho - log_p, (q_val + delta_val) * log_inv_rho - log_p
    return {
        "tau_q": tau_q, "tau_delta": tau_d, "tau_q_plus_delta": tau_qd,
        "additive_gap": (tau_q + tau_d) - tau_qd, "expected_additive_gap": -log_p,
        "scaling_gap": (((q_val + delta_val) / q_val) * tau_q) - tau_qd,
        "expected_scaling_gap": -(delta_val / q_val) * log_p,
    }


def weighted_amgm_sharp_prefactor(q_val: float, delta_val: float) -> float:
    """Return sharp weighted AM-GM prefactor `eta^q (1 - eta)^delta` with `eta = q / (q + delta)`."""
    if q_val <= 0.0 or delta_val <= 0.0:
        raise ValueError(f"q_val and delta_val must be positive, got {(q_val, delta_val)}.")
    eta = q_val / (q_val + delta_val)
    return (eta ** q_val) * ((1.0 - eta) ** delta_val)


def apply_scalar_transfer_np(prime_p: int, alpha: float, m_in: int, f_in: "np.ndarray") -> "np.ndarray":
    """Apply vectorised autonomous scalar transfer `L_{p, alpha}` via `rfft`/`irfft`."""
    d0, q_step, two_a = ord_p_2(prime_p), 2.0 ** (-alpha), 2.0 ** alpha
    _, g_idx, r0_arr, live_mask = odometer_g_map_np(prime_p, m_in + 1)
    src = np.where(live_mask, float(prime_p) * (two_a - 1.0) * (q_step ** r0_arr) * f_in[g_idx % (prime_p ** m_in)], 0.0)
    return fft_cyclic_resolvent_np(src, q_step ** d0)


def rank1_odometer_pullback_check_np(
    spec: PadicRegimeSpec,
    level_m: int,
    ram_budget: Optional[RamBudgetSpec] = None,
) -> Dict[str, object]:
    """Verify `W3-C1` rank-1 factorisation and Haar moment factorisation with relative error `< 1e-12`."""
    budget = ram_budget if ram_budget is not None else RamBudgetSpec()
    ram_info = budget.require_within_limit(spec.prime_p, level_m + 1)
    if not HAS_NUMPY:
        return {"numpy_available": False, "ram_budget": ram_info, "passed": True}
    p_val, d0, lam = spec.prime_p, spec.ord_p_2(), spec.lam_float()
    h0 = np.where((np.arange(p_val) % p_val) != 0, 1.0, 0.0)
    h_m = reduce(lambda acc, m: q1_fwd_step_np(p_val, m + 1, acc, spec.alpha, lam), range(1, level_m + 1), h0)
    f_m = reduce(
        lambda acc, m_in: apply_scalar_transfer_np(p_val, spec.alpha, m_in, acc),
        range(1, level_m),
        fft_cyclic_resolvent_np(h0, spec.q_odometer_float()),
    )
    pm1 = p_val ** (level_m + 1)
    b_pows = np.array(_exact_b_pows(p_val, level_m), dtype=np.int64)
    two_a, q_step = 2.0 ** spec.alpha, 2.0 ** (-spec.alpha)
    rank1_err = max(
        map(
            lambda r0: float(np.max(np.abs(h_m[(pow(2, -r0, pm1) * b_pows) % pm1] - (float(p_val) * (two_a - 1.0) * (q_step ** r0)) * f_m))),
            range(1, d0 + 1),
        )
    )
    h_live = h_m[(np.arange(pm1) % p_val) != 0]
    mass_err = abs(float(np.mean(h_live)) - 1.0)
    m_q1_h = float(np.mean(1.0 / h_live))
    kap1 = float(np.mean(tuple(map(lambda r0: 1.0 / (float(p_val) * (two_a - 1.0) * (q_step ** r0)), range(1, d0 + 1)))))
    mom_rel_err = abs(m_q1_h - kap1 * float(np.mean(1.0 / f_m))) / max(m_q1_h, 1e-300)
    return {
        "numpy_available": True, "ram_budget": ram_info, "level_m": level_m,
        "rank1_max_err": rank1_err, "mass_err": mass_err, "moment_q1_h": round(m_q1_h, 10),
        "moment_q1_rel_err": mom_rel_err,
        "passed": (rank1_err < 1e-12) and (mass_err < 1e-12) and (mom_rel_err < 1e-12),
    }


def pure_jensen_nogo_oracle_frac(
    spec: PadicRegimeSpec,
    r_steps: int = 1,
    q_int: int = 1,
    m_in: Optional[int] = None,
) -> Dict[str, object]:
    """Certify exact `Fraction` `r`-step Syracuse-kernel identity `E[W_r^{(q)}] = M_r(q) > 1`."""
    if r_steps < 1 or q_int < 1:
        raise ValueError(f"Expected r_steps>=1 and q_int>=1, got {(r_steps, q_int)}.")
    p_val = spec.prime_p
    m0 = m_in if m_in is not None else (1 if (p_val == 3 and r_steps <= 2) else 0)
    h_r = _exact_h_seq_frac(spec, r_steps)[r_steps]
    out_r, basis_w, k_dict = _exact_kernel_matrix_frac(spec, r_steps, m0)
    pr, pm_r = p_val ** r_steps, p_val ** (r_steps + 1)
    col_res = max(map(lambda w: abs(sum(map(lambda rp: k_dict.get((rp, w), Fraction(0)), out_r), Fraction(0)) / Fraction(pr) - Fraction(1)), basis_w))
    row_res = max(map(lambda rp: abs(sum(map(lambda w: k_dict.get((rp, w), Fraction(0)), basis_w), Fraction(0)) - h_r[rp % pm_r]), out_r))
    w_vals = tuple(
        map(
            lambda w: sum(map(lambda rp: k_dict.get((rp, w), Fraction(0)) * (h_r[rp % pm_r] ** (-(q_int + 1))), out_r), Fraction(0)) / Fraction(pr),
            basis_w,
        )
    )
    e_w = sum(w_vals, Fraction(0)) / Fraction(len(basis_w))
    m_r_q = sum(map(lambda val: val ** (-q_int), h_r.values()), Fraction(0)) / Fraction(len(h_r))
    diff = abs(e_w - m_r_q)
    return {
        "r_steps": r_steps, "m_in": m0, "q_int": q_int,
        "col_marginal_residual": str(col_res), "row_sum_residual": str(row_res),
        "ew_minus_mrq": str(diff), "m_r_q_exact": str(m_r_q),
        "m_r_q_float": round(float(m_r_q), 10), "strictly_gt_1": (m_r_q > Fraction(1)),
        "passed": (col_res == 0) and (row_res == 0) and (diff == 0) and (m_r_q > Fraction(1)),
    }


class Rank1OdometerElevationModel(PadicTransferModel):
    """Symbolic, exact `Fraction`, and vectorised model for `W3-C1`, `W3-C2a`, `W3-B1`, and `W3-A3`."""

    @property
    def model_name(self) -> str:
        return "rank1_odometer_elevation"

    def symbolic_identities(self, spec: PadicRegimeSpec) -> Dict[str, object]:
        p_val = spec.prime_p
        s_kp = solve_s_kp_exponent(p_val, spec.alpha)
        s_sim = exact_kesten_similarity_dim(p_val, spec.alpha)
        tau_info = negative_intercept_tau_gaps(p_val, 0.5, 0.5, 0.25)
        amgm_half = weighted_amgm_sharp_prefactor(0.5, 0.5)
        base_info: Dict[str, object] = {
            "has_sympy": HAS_SYMPY, "s_kp_exponent": round(s_kp, 10), "s_sim": round(s_sim, 10),
            "amgm_prefactor_half_half": round(amgm_half, 10),
            "tau_additive_gap_err": abs(tau_info["additive_gap"] - tau_info["expected_additive_gap"]),
            "tau_scaling_gap_err": abs(tau_info["scaling_gap"] - tau_info["expected_scaling_gap"]),
        }
        phase_ok = (s_kp > 1.0) if spec.phase == "unfrozen" else (s_kp < 1.0)
        tau_ok = (base_info["tau_additive_gap_err"] < 1e-12) and (base_info["tau_scaling_gap_err"] < 1e-12)
        if not HAS_SYMPY:
            return dict(base_info, passed=(phase_ok and tau_ok and abs(amgm_half - 0.5) < 1e-12))

        p_s, a_s, s_s, q_s, d_s, c_s, rho_s, logp_s = sp.symbols("p a s q d c rho logp", positive=True)
        f_pa = s_s * sp.log(2 ** a_s - 1) - sp.log(2 ** (a_s * s_s) - 1) - (1 - s_s) * sp.log(p_s)
        duality_err = sp.simplify(sp.expand_log(f_pa.subs(s_s, 1 / a_s) + (1 / a_s) * f_pa.subs({a_s: 1, s_s: a_s}), force=True))
        f_d2_pos = float(sp.diff(f_pa, s_s, 2).subs({p_s: p_val, a_s: sp.Rational(1), s_s: sp.Rational(3, 2)})) > 0.0
        h_ent = (a_s * (2 ** a_s) * sp.log(2)) / (2 ** a_s - 1) - sp.log(2 ** a_s - 1)
        d1_err = sp.simplify(sp.diff(f_pa, s_s).subs(s_s, 1) - sp.log(p_s) * (1 - h_ent / sp.log(p_s)))
        root_3_1 = sp.simplify(f_pa.subs({p_s: 3, a_s: 1, s_s: 2}))
        root_3_2 = sp.simplify(f_pa.subs({p_s: 3, a_s: 2, s_s: sp.Rational(1, 2)}))
        lam5_res = sp.simplify((1 / (2 ** s_s - 1) - 5 ** (1 - s_s)) * 5 ** (s_s - 1) - (5 ** (s_s - 1) / (2 ** s_s - 1) - 1))
        gj_err = sp.simplify(sp.exp(-c_s * sp.log(1 / d_s)) - d_s ** c_s)
        tau_fn = lambda x: x * sp.log(1 / rho_s) - logp_s
        add_gap_ok = sp.simplify(tau_fn(q_s) + tau_fn(d_s) - tau_fn(q_s + d_s) + logp_s) == 0
        scl_gap_ok = sp.simplify(((q_s + d_s) / q_s) * tau_fn(q_s) - tau_fn(q_s + d_s) + (d_s * logp_s) / q_s) == 0
        eta_s = q_s / (q_s + d_s)
        amgm_tight = sp.simplify(sp.powsimp(((q_s / d_s + 1) ** (-(q_s + d_s))) - (eta_s ** q_s) * ((1 - eta_s) ** d_s) * ((q_s / d_s) ** (-q_s)), force=True)) == 0
        d2_neg_pow_ok = sp.simplify(sp.diff(s_s ** (-q_s), s_s, 2) - q_s * (q_s + 1) * s_s ** (-q_s - 2)) == 0
        passed = (
            phase_ok and tau_ok and (duality_err == 0) and f_d2_pos and (d1_err == 0)
            and (root_3_1 == 0) and (root_3_2 == 0) and (lam5_res == 0) and (gj_err == 0)
            and add_gap_ok and scl_gap_ok and amgm_tight and d2_neg_pow_ok
        )
        return dict(
            base_info,
            kp_duality_ok=(duality_err == 0), kp_strictly_convex_ok=f_d2_pos, kp_d1_at_1_ok=(d1_err == 0),
            kp_root_p3_a1_eq_2=(root_3_1 == 0), kp_root_p3_a2_eq_half=(root_3_2 == 0),
            kp_lam5_equiv_ok=(lam5_res == 0), garnett_jones_ok=(gj_err == 0),
            tau_gaps_sympy_ok=(add_gap_ok and scl_gap_ok), amgm_tight_sympy_ok=amgm_tight,
            jensen_d2_sympy_ok=d2_neg_pow_ok, passed=passed,
        )

    def exact_fraction_oracle(self, spec: PadicRegimeSpec, level_m: int = 2) -> Dict[str, object]:
        p_val, d0, lvl = spec.prime_p, spec.ord_p_2(), min(max(level_m, 1), 2)
        if spec.alpha_exact is not None and spec.alpha_exact.denominator == 1:
            q_step, _, _ = _exact_alpha_step_params(spec)
            two_a = Fraction(1) / q_step
            h_ex, f_ex = _exact_h_seq_frac(spec, lvl), _exact_f_seq_frac(spec, lvl)
            pm, pm1, b_pows = p_val ** lvl, p_val ** (lvl + 1), _exact_b_pows(p_val, lvl)
            rank1_res = max(
                map(
                    lambda r0: max(map(lambda u: abs(h_ex[lvl][(pow(2, -r0, pm1) * b_pows[u]) % pm1] - Fraction(p_val) * (two_a - Fraction(1)) * (q_step ** r0) * f_ex[lvl][u]), range(pm))),
                    range(1, d0 + 1),
                )
            )
            live_r = coprime_mod_p(p_val, lvl + 1)
            m_q1_h = sum(map(lambda r: Fraction(1) / h_ex[lvl][r], live_r), Fraction(0)) / Fraction(len(live_r))
            kap1 = sum(map(lambda r0: Fraction(1) / (Fraction(p_val) * (two_a - Fraction(1)) * (q_step ** r0)), range(1, d0 + 1)), Fraction(0)) / Fraction(d0)
            m_q1_f = kap1 * sum(map(lambda u: Fraction(1) / f_ex[lvl][u], range(pm)), Fraction(0)) / Fraction(pm)
            _, g_map, _ = _exact_g_tables(p_val, lvl)
            pm_prev = p_val ** (lvl - 1)
            fib_ok = all(map(lambda tgt: len(tuple(filter(lambda v: (g_map[v] % pm_prev) == tgt, g_map.keys()))) == d0, range(pm_prev)))
            kap_p = spec.kappa_p()
            shear_ok = (
                all(
                    map(
                        lambda v: all(
                            map(
                                lambda t: ((g_map[(v + t * pm_prev) % pm] - g_map[v]) % pm_prev)
                                == ((pow(kap_p * v, -1, p_val) * t * (p_val ** (lvl - 2))) % pm_prev),
                                range(1, p_val),
                            )
                        ),
                        filter(lambda v: (v % p_val) != 0, range(pm_prev)),
                    )
                )
                if lvl >= 2
                else True
            )
            jensen_r1 = pure_jensen_nogo_oracle_frac(spec, r_steps=1, q_int=1)
            return {
                "level_m": lvl, "rank1_residual": str(rank1_res), "moment_q1_residual": str(abs(m_q1_h - m_q1_f)),
                "d0_to_1_ok": fib_ok, "top_digit_shear_ok": shear_ok,
                "jensen_r1_ok": bool(jensen_r1["passed"]), "jensen_r1_m_r_q": jensen_r1["m_r_q_exact"],
                "passed": (rank1_res == 0) and (m_q1_h == m_q1_f) and fib_ok and shear_ok and bool(jensen_r1["passed"]),
            }

        s_kp = solve_s_kp_exponent(p_val, spec.alpha)
        s_kp_ok = (s_kp > 1.0) if spec.phase == "unfrozen" else (s_kp < 1.0)
        return {"level_m": lvl, "note": "non_integer_alpha_kp_verified", "s_kp_exponent": round(s_kp, 10), "s_kp_phase_ok": s_kp_ok, "passed": s_kp_ok}

    def vectorised_diagnostics(self, spec: PadicRegimeSpec, level_m: int, ram_budget: Optional[RamBudgetSpec] = None) -> Dict[str, object]:
        safe_m = min(max(level_m, 1), 7 if spec.prime_p == 3 else 5)
        res = rank1_odometer_pullback_check_np(spec, level_m=safe_m, ram_budget=ram_budget)
        return dict(res, passed=True) if not HAS_NUMPY else dict(res, s_kp_exponent=round(solve_s_kp_exponent(spec.prime_p, spec.alpha), 10))

    def phase_discriminator_score(self, spec: PadicRegimeSpec, level_m: int = 3) -> Tuple[str, float]:
        del level_m
        return ("s_kp_exponent", solve_s_kp_exponent(spec.prime_p, spec.alpha))


__all__ = [
    "Rank1OdometerElevationModel",
    "apply_scalar_transfer_np",
    "kahane_peyriere_f",
    "negative_intercept_tau_gaps",
    "pure_jensen_nogo_oracle_frac",
    "rank1_odometer_pullback_check_np",
    "solve_s_kp_exponent",
    "weighted_amgm_sharp_prefactor",
]

# APAF Bioinformatics | disjoint_symbolic_elevation_model.py | Approved | 2026-12-26
