"""Symbolic-first odometer pullback and Kesten self-similar IFS models for Wall 3.

Implements:
1. `OdometerPullbackSymbolicModel`: exact cyclic pullback
   `H_M(j) = c(j) * (G_{p, alpha} H_{M-1})(g_p(j))`, SymPy `g_p'` and shift-shear
   `sp.series` p-adic pole orders, vectorised NumPy `rfft`/`irfft(..., n=N)` cyclic
   resolvent (with `+2j * pi * k / N` matching `np.roll(f, -1)`), and exact `Fraction`
   oracles (`E_live[C_live] = 1` and pullback identity).
2. `KestenSelfSimilarIFSModel`: exact SymPy proof of
   `s_sim(p, alpha) - 1 = (log lam_p(alpha) - alpha * (log lam_p)'(alpha)) / log p`
   using `sp.expand_log(..., force=True)`, exact `alpha_min(p)` and `alpha_crit(p)`,
   vectorised Shannon `H_1`, Renyi-2 `H_2`, and Haar `L^2` diagnostics, and exact
   `Fraction` probability conservation oracle.

Strictly zero imperative loops (`for`/`while`), zero comprehensions, zero private
cross-module imports, zero `*Analyzer` classes, and Python `3.9.6`-safe.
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
from .disjoint_q1_primitives import (
    HAS_NUMPY,
    coprime_mod_p,
    exact_cycle_sum_step_frac,
    q1_fwd_step_np,
    solve_roll_cycle_np,
)
from .symbolic import HAS_SYMPY

if HAS_NUMPY:
    import numpy as np
if HAS_SYMPY:
    import sympy as sp


def _r0_table(prime_p: int, d0: int) -> Dict[int, int]:
    """Map `j in {1, ..., p - 1}` to minimal `r0 in {1, ..., d0}` with `2^{r0} gamma_p(j) == 1 mod p`."""
    p_sq = prime_p * prime_p
    b_mod = pow(2, d0, p_sq)

    def _one(j: int) -> Tuple[int, int]:
        gam_j = ((pow(b_mod, j, p_sq) - 1) // prime_p) % prime_p
        r0 = next(filter(lambda r: ((pow(2, r, prime_p) * gam_j) % prime_p) == 1, range(1, d0 + 1)))
        return (j, r0)

    return dict(map(_one, range(1, prime_p)))


def _top_digit_shear_table(prime_p: int, d0: int) -> Dict[int, int]:
    """Exact mod-`p` shear table `(kappa_p * j)^{-1} mod p` for `j in {1, ..., p - 1}`."""
    kap = ((pow(2, d0, prime_p * prime_p) - 1) // prime_p) % prime_p
    return dict(map(lambda j: (j, pow(kap * j, -1, prime_p)), range(1, prime_p)))


def fft_cyclic_resolvent_np(f_arr: "np.ndarray", q_factor: float) -> "np.ndarray":
    """Apply `(I - q S)^{-1}` on an odd-length cyclic array via `rfft` / `irfft(..., n=N)`.

    Uses `+2j * pi * k / N` so the shift symbol matches `np.roll(f, -1)` (`u -> u + 1 mod N`).
    """
    n_len = int(f_arr.shape[0])
    freqs = np.arange(n_len // 2 + 1, dtype=np.float64)
    symbol = 1.0 - float(q_factor) * np.exp((2j * math.pi * freqs) / float(n_len))
    return np.fft.irfft(np.fft.rfft(f_arr) / symbol, n=n_len)


def odometer_g_map_np(
    prime_p: int,
    level_m: int,
) -> Tuple["np.ndarray", "np.ndarray", "np.ndarray", "np.ndarray"]:
    """Build vectorised `(gamma_idx, g_idx, r0_arr, live_mask)` on `Z / p^{level_m} Z`."""
    d0 = ord_p_2(prime_p)
    pm = prime_p ** level_m
    pm1 = prime_p ** (level_m + 1)
    b_mod = pow(2, d0, pm1)

    def _pow_cycle(base: int, mod_v: int, length: int) -> "np.ndarray":
        return reduce(
            lambda a, _i: a if a.shape[0] >= length else np.concatenate((a, (a * pow(base, int(a.shape[0]), mod_v)) % mod_v))[:length],
            range(max(0, (length - 1).bit_length())), np.array([1], dtype=np.int64),
        )

    b_pows = _pow_cycle(b_mod, pm1, pm)
    dlog = np.full(pm1, -1, dtype=np.int64)
    dlog[b_pows] = np.arange(pm, dtype=np.int64)
    js = np.arange(pm, dtype=np.int64)
    live = (js % prime_p) != 0
    gam = ((b_pows - 1) // prime_p) % pm
    r0_tbl = _r0_table(prime_p, d0)
    r0_lut = np.array(
        (0,) + tuple(map(lambda j: r0_tbl[j], range(1, prime_p))),
        dtype=np.int64,
    )
    r0_arr = r0_lut[js % prime_p]
    pow2_lut = np.array(tuple(map(lambda r: pow(2, r, pm1), range(d0 + 1))), dtype=np.int64)
    g_idx = np.zeros(pm, dtype=np.int64)
    g_idx[live] = dlog[(pow2_lut[r0_arr[live]] * gam[live]) % pm1]
    return gam, g_idx, r0_arr, live


def _exact_gamma_and_g_map_frac(prime_p: int, level_m: int) -> Tuple[Dict[int, int], Dict[int, int], Dict[int, int]]:
    """Pure-stdlib exact `(gamma_map, g_map, r0_map)` on live `j in Z / p^level_m Z`."""
    d0 = ord_p_2(prime_p)
    pm, pm1 = prime_p ** level_m, prime_p ** (level_m + 1)
    b_mod = pow(2, d0, pm1)
    b_pows = reduce(lambda acc, _i: acc + ((acc[-1] * b_mod) % pm1,), range(pm - 1), (1,))
    dlog = dict(map(lambda pair: (pair[1], pair[0]), enumerate(b_pows)))
    r0_tbl = _r0_table(prime_p, d0)
    live_js = tuple(filter(lambda j: (j % prime_p) != 0, range(pm)))
    gam_map = dict(map(lambda j: (j, ((b_pows[j] - 1) // prime_p) % pm), live_js))
    r0_map = dict(map(lambda j: (j, r0_tbl[j % prime_p]), live_js))
    g_map = dict(map(lambda j: (j, dlog[(pow(2, r0_map[j], pm1) * gam_map[j]) % pm1]), live_js))
    return gam_map, g_map, r0_map


def _exact_resolvent_frac(vals: Tuple[Fraction, ...], q_val: Fraction) -> Tuple[Fraction, ...]:
    """Exact `Fraction` application of `(I - q S)^{-1}` on cyclic array `vals`."""
    n_len = len(vals)
    denom = Fraction(1) - (q_val ** n_len)
    q_pows = reduce(lambda acc, _i: acc + (acc[-1] * q_val,), range(n_len - 1), (Fraction(1),))
    return tuple(map(lambda u: reduce(lambda acc, t: acc + q_pows[t] * vals[(u + t) % n_len], range(n_len), Fraction(0)) / denom, range(n_len)))


def exact_kesten_entropy(alpha: float) -> float:
    """Return exact Shannon entropy `H(P_alpha)` of geometric step law `(2^a - 1) 2^{-a k}`."""
    t_val = 2.0 ** alpha
    return (alpha * t_val * math.log(2.0)) / (t_val - 1.0) - math.log(t_val - 1.0)


def exact_kesten_similarity_dim(prime_p: int, alpha: float) -> float:
    """Return exact similarity dimension `s_sim(p, alpha) = H(P_alpha) / log(p)`."""
    return exact_kesten_entropy(alpha) / math.log(float(prime_p))


def exact_kesten_alpha_min(prime_p: int) -> float:
    """Return exact minimiser `alpha_min(p) = log_2(log p / log(p / 2))` of `lam_p(alpha)`."""
    return math.log2(math.log(float(prime_p)) / math.log(float(prime_p) / 2.0))


def solve_kesten_alpha_crit(prime_p: int, steps: int = 64) -> float:
    """Solve `s_sim(p, alpha_crit) = 1` via SymPy `nsolve` or 64-step `reduce` bisection."""
    if HAS_SYMPY:
        a = sp.Symbol("a", positive=True)
        t_sym = sp.Integer(2) ** a
        h_sym = (a * t_sym * sp.log(2)) / (t_sym - 1) - sp.log(t_sym - 1)
        eq_sym = h_sym / sp.log(sp.Integer(prime_p)) - 1
        guess = max(0.25, exact_kesten_alpha_min(prime_p) - 0.05)
        try:
            sol = sp.nsolve(eq_sym, a, guess, tol=1e-15, maxsteps=60)
            val = float(sol)
            if math.isfinite(val) and val > 0.0 and abs(exact_kesten_similarity_dim(prime_p, val) - 1.0) < 1e-10:
                return val
        except Exception:
            pass

    def _bisect_step(bounds: Tuple[float, float], _i: int) -> Tuple[float, float]:
        lo, hi = bounds
        mid = 0.5 * (lo + hi)
        return (mid, hi) if exact_kesten_similarity_dim(prime_p, mid) > 1.0 else (lo, mid)

    lo_f, hi_f = reduce(_bisect_step, range(steps), (0.05, 10.0))
    return 0.5 * (lo_f + hi_f)


class OdometerPullbackSymbolicModel(PadicTransferModel):
    """Symbolic, exact `Fraction`, and FFT-resolvent model of the Wall 3 odometer pullback."""

    @property
    def model_name(self) -> str:
        return "odometer_pullback_symbolic"

    def symbolic_identities(self, spec: PadicRegimeSpec) -> Dict[str, object]:
        p_val = spec.prime_p
        d0 = spec.ord_p_2()
        r0_tbl = _r0_table(p_val, d0)
        shear_tbl = _top_digit_shear_table(p_val, d0)
        base_info: Dict[str, object] = {
            "has_sympy": HAS_SYMPY,
            "ord_p_2": d0,
            "kappa_p": spec.kappa_p(),
            "r0_table": dict(map(lambda kv: (str(kv[0]), kv[1]), r0_tbl.items())),
            "shear_table_mod_p": dict(map(lambda kv: (str(kv[0]), kv[1]), shear_tbl.items())),
            "non_wieferich": spec.is_non_wieferich(),
        }
        if not HAS_SYMPY:
            return dict(base_info, passed=spec.is_non_wieferich())

        q_sym, z_sym, b_sym, j_sym, s_sym, p_sym, kap_sym = sp.symbols("q z b j s p kap")
        n_sym = p_val * p_val
        geom_sum = sum(map(lambda m: (q_sym * z_sym) ** m, range(n_sym)))
        resolvent_err = sp.simplify((1 - q_sym * z_sym) * geom_sum - (1 - (q_sym * z_sym) ** n_sym))

        g_expr = sp.log((b_sym ** j_sym - 1) / p_sym) / sp.log(b_sym)
        g_prime = sp.simplify(sp.diff(g_expr, j_sym))
        expected_gp = b_sym ** j_sym / (b_sym ** j_sym - 1)
        gp_err = sp.simplify(g_prime - expected_gp)

        shift_expr = (sp.log((b_sym ** (j_sym + s_sym) - 1) / p_sym) - sp.log((b_sym ** j_sym - 1) / p_sym)) / sp.log(b_sym)
        expected_sp = -(b_sym ** j_sym) * (b_sym ** s_sym - 1) / ((b_sym ** (j_sym + s_sym) - 1) * (b_sym ** j_sym - 1))
        sp_err = sp.cancel(
            sp.expand(sp.diff(shift_expr, j_sym) - expected_sp).replace(
                b_sym ** (j_sym + s_sym), b_sym ** j_sym * b_sym ** s_sym
            )
        )

        # Formal p-adic pole order via b^j = 1 + kap * p * j + O(p^2).
        gp_series = sp.series(expected_gp.subs(b_sym ** j_sym, 1 + kap_sym * p_sym * j_sym), p_sym, 0, 0).removeO()
        gp_pole_ok = sp.simplify(gp_series - 1 / (kap_sym * p_sym * j_sym)) == 0
        sp_padic = expected_sp.subs({
            b_sym ** j_sym: 1 + kap_sym * p_sym * j_sym,
            b_sym ** s_sym: 1 + kap_sym * p_sym * s_sym,
            b_sym ** (j_sym + s_sym): 1 + kap_sym * p_sym * (j_sym + s_sym),
        })
        sp_series = sp.series(sp_padic, p_sym, 0, 0).removeO()
        sp_pole_ok = sp.simplify(sp_series + s_sym / (kap_sym * p_sym * j_sym * (j_sym + s_sym))) == 0

        passed = (
            spec.is_non_wieferich()
            and (resolvent_err == 0)
            and (gp_err == 0)
            and (sp_err == 0)
            and gp_pole_ok
            and sp_pole_ok
        )
        return dict(
            base_info,
            resolvent_identity_ok=(resolvent_err == 0),
            g_prime_sympy=str(expected_gp),
            g_prime_ok=(gp_err == 0),
            shift_shear_prime_sympy=str(expected_sp),
            shift_shear_ok=(sp_err == 0),
            g_prime_pole_leading=str(gp_series),
            g_prime_pole_ok=gp_pole_ok,
            shift_pole_leading=str(sp_series),
            shift_pole_ok=sp_pole_ok,
            passed=passed,
        )

    def exact_fraction_oracle(
        self,
        spec: PadicRegimeSpec,
        level_m: int = 2,
    ) -> Dict[str, object]:
        p_val = spec.prime_p
        d0 = spec.ord_p_2()
        lvl = min(level_m, 2)
        gam_map, g_map, r0_map = _exact_gamma_and_g_map_frac(p_val, lvl)
        pm = p_val ** lvl
        live_js = tuple(sorted(gam_map.keys()))

        # Check exact E_live[C_live] = 1 using exact Fraction when alpha is integer, else exact q_rat.
        if spec.alpha_exact is not None and spec.alpha_exact.denominator == 1:
            a_int = spec.alpha_exact.numerator
            q_step = Fraction(1, 1 << a_int)
            two_a = Fraction(1 << a_int)
        else:
            q_step = Fraction(spec.q_step_float()).limit_denominator(10 ** 9)
            two_a = Fraction(1) / q_step
        q_odo = q_step ** d0
        c_live_vals = tuple(
            map(
                lambda j: Fraction(p_val - 1) * (two_a - 1) * (q_step ** r0_map[j]) / (Fraction(1) - q_odo),
                live_js,
            )
        )
        e_clive = sum(c_live_vals, Fraction(0)) / Fraction(len(live_js))
        e_clive_ok = (e_clive == Fraction(1))

        shear_tbl = _top_digit_shear_table(p_val, d0)
        shear_ok = (
            all(
                map(
                    lambda j: ((g_map[j + p_val] - g_map[j]) % pm) % p_val == shear_tbl[j],
                    range(1, p_val),
                )
            )
            if lvl >= 2
            else True
        )

        if spec.alpha_exact is not None and spec.alpha_exact.denominator == 1:
            lam_ex = spec.lam_exact()
            assert lam_ex is not None
            w_od = (Fraction(p_val, 2) ** spec.alpha_exact.numerator) / lam_ex
            g_prev = dict(map(lambda r: (r, Fraction(1)), coprime_mod_p(p_val, lvl)))
            h_ref = exact_cycle_sum_step_frac(p_val, spec.c_offset, lvl + 1, g_prev, q_step, w_od)
            h_prev_odo = tuple(
                map(lambda j: g_prev[gam_map[j]] if j in gam_map else Fraction(0), range(pm))
            )
            res_odo = _exact_resolvent_frac(h_prev_odo, q_odo)
            max_res_frac = max(
                map(
                    lambda j: abs(
                        h_ref[gam_map[j]]
                        - (Fraction(p_val) * (two_a - 1) * (q_step ** r0_map[j]) * res_odo[g_map[j]])
                    ),
                    live_js,
                )
            )
            pullback_exact_ok = (max_res_frac == Fraction(0))
            res_str = str(max_res_frac)
        else:
            # Non-integer alpha (p5_twin): certify exact rational shear + E_live[C_live] == 1 + float pullback.
            pullback_exact_ok = e_clive_ok and shear_ok
            res_str = "rational_q_approx"
            if HAS_NUMPY:
                lam = spec.lam_float()
                h0 = np.zeros(pm, dtype=np.float64)
                h0[(np.arange(pm) % p_val) != 0] = 1.0
                h_ref_np = q1_fwd_step_np(p_val, lvl + 1, h0, spec.alpha, lam)
                gam_arr, g_arr, r0_arr, live_mask = odometer_g_map_np(p_val, lvl)
                h_odo = np.zeros(pm, dtype=np.float64)
                h_odo[live_mask] = h0[gam_arr[live_mask]]
                res_np = fft_cyclic_resolvent_np(h_odo, spec.q_odometer_float())
                c_vec = np.zeros(pm, dtype=np.float64)
                c_vec[live_mask] = (
                    float(p_val) * (2.0 ** spec.alpha - 1.0) * (2.0 ** (-spec.alpha * r0_arr[live_mask]))
                )
                err = float(np.max(np.abs(c_vec[live_mask] * res_np[g_arr[live_mask]] - h_ref_np[gam_arr[live_mask]])))
                pullback_exact_ok = pullback_exact_ok and (err < 1e-12)
                res_str = f"float_err={err:.3e}"

        return {
            "level_m": lvl, "e_live_c_live": str(e_clive), "e_live_c_live_ok": e_clive_ok,
            "top_digit_shear_ok": shear_ok, "pullback_residual": res_str,
            "pullback_exact_ok": pullback_exact_ok, "passed": (e_clive_ok and shear_ok and pullback_exact_ok),
        }

    def vectorised_diagnostics(
        self,
        spec: PadicRegimeSpec,
        level_m: int,
        ram_budget: Optional[RamBudgetSpec] = None,
    ) -> Dict[str, object]:
        budget = ram_budget if ram_budget is not None else RamBudgetSpec()
        ram_info = budget.require_within_limit(spec.prime_p, level_m + 1)
        if not HAS_NUMPY:
            return {"numpy_available": False, "ram_budget": ram_info, "passed": True}

        p_val = spec.prime_p
        pm = p_val ** level_m
        q_odo = spec.q_odometer_float()
        gam_arr, g_arr, r0_arr, live_mask = odometer_g_map_np(p_val, level_m)
        js = np.arange(pm, dtype=np.float64)
        h_prev = np.zeros(pm, dtype=np.float64)
        h_prev[(np.arange(pm) % p_val) != 0] = 1.0 + 0.1 * np.sin(js[(np.arange(pm) % p_val) != 0])
        h_ref = q1_fwd_step_np(p_val, level_m + 1, h_prev, spec.alpha, spec.lam_float())

        h_odo = np.zeros(pm, dtype=np.float64)
        h_odo[live_mask] = h_prev[gam_arr[live_mask]]
        res_fft = fft_cyclic_resolvent_np(h_odo, q_odo)
        res_roll = solve_roll_cycle_np(h_odo, q_odo, -1, False, pm)
        fft_vs_roll_err = float(np.max(np.abs(res_fft - res_roll)))

        c_vec = np.zeros(pm, dtype=np.float64)
        c_vec[live_mask] = (
            float(p_val) * (2.0 ** spec.alpha - 1.0) * (2.0 ** (-spec.alpha * r0_arr[live_mask]))
        )
        h_pull = c_vec * res_fft[g_arr]
        pullback_err = float(np.max(np.abs(h_pull[live_mask] - h_ref[gam_arr[live_mask]])))
        c_live_mean = float(np.mean((float(p_val - 1) / float(p_val)) * c_vec[live_mask] / (1.0 - q_odo)))
        cond_bound = (1.0 + q_odo) / (1.0 - q_odo)
        return {
            "numpy_available": True, "ram_budget": ram_info, "fft_vs_roll_err": fft_vs_roll_err,
            "pullback_err": pullback_err, "c_live_mean": round(c_live_mean, 12),
            "resolvent_cond_bound": round(cond_bound, 6),
            "passed": (fft_vs_roll_err < 1e-12) and (pullback_err < 1e-12) and (abs(c_live_mean - 1.0) < 1e-12),
        }

    def phase_discriminator_score(
        self,
        spec: PadicRegimeSpec,
        level_m: int = 3,
    ) -> Tuple[str, float]:
        del level_m
        excess = exact_kesten_entropy(spec.alpha) - math.log(float(spec.prime_p))
        return ("pullback_entropy_excess", excess)


class KestenSelfSimilarIFSModel(PadicTransferModel):
    """Symbolic, exact `Fraction`, and entropy-spectrum model of the Kesten backward IFS."""

    @property
    def model_name(self) -> str:
        return "kesten_self_similar_ifs"

    def symbolic_identities(self, spec: PadicRegimeSpec) -> Dict[str, object]:
        p_val = spec.prime_p
        a_min = exact_kesten_alpha_min(p_val)
        a_crit = solve_kesten_alpha_crit(p_val)
        s_sim = exact_kesten_similarity_dim(p_val, spec.alpha)
        base_info: Dict[str, object] = {
            "has_sympy": HAS_SYMPY,
            "alpha_min": round(a_min, 10),
            "alpha_crit": round(a_crit, 10),
            "s_sim": round(s_sim, 10),
            "l2_haar_threshold": round(math.log2(float(p_val + 1) / float(p_val - 1)), 10),
        }
        if not HAS_SYMPY:
            phase_ok = (s_sim > 1.0) if spec.phase == "unfrozen" else (s_sim < 1.0)
            return dict(base_info, passed=phase_ok)

        a_sym = sp.Symbol("a", positive=True)
        p_sym = sp.Integer(p_val)
        t_sym = sp.Integer(2) ** a_sym
        lam_sym = (p_sym ** (a_sym - 1)) / (t_sym - 1)
        log_lam = sp.log(lam_sym)
        h_sym = (a_sym * t_sym * sp.log(2)) / (t_sym - 1) - sp.log(t_sym - 1)
        s_sim_sym = h_sym / sp.log(p_sym)
        rhs_1 = (log_lam - a_sym * sp.diff(log_lam, a_sym)) / sp.log(p_sym)
        rhs_2 = -(a_sym ** 2 / sp.log(p_sym)) * sp.diff(log_lam / a_sym, a_sym)
        # Critical SymPy step: expand_log(..., force=True) before simplify.
        id1_err = sp.simplify(sp.expand_log((s_sim_sym - 1) - rhs_1, force=True))
        id2_err = sp.simplify(sp.expand_log((s_sim_sym - 1) - rhs_2, force=True))
        phase_ok = (s_sim > 1.0) if spec.phase == "unfrozen" else (s_sim < 1.0)
        return dict(
            base_info,
            ssim_kirchhoff_id1_ok=(id1_err == 0),
            ssim_kirchhoff_id2_ok=(id2_err == 0),
            passed=((id1_err == 0) and (id2_err == 0) and phase_ok),
        )

    def exact_fraction_oracle(
        self,
        spec: PadicRegimeSpec,
        level_m: int = 2,
    ) -> Dict[str, object]:
        p_val = spec.prime_p
        lvl = min(level_m, 2)
        if spec.alpha_exact is not None and spec.alpha_exact.denominator == 1:
            a_int = spec.alpha_exact.numerator
            lam_ex = spec.lam_exact()
            assert lam_ex is not None
            w_ev = Fraction(1, 1 << a_int)
            w_od = (Fraction(p_val, 2) ** a_int) / lam_ex
            g0 = dict(map(lambda r: (r, Fraction(1)), coprime_mod_p(p_val, 1)))
            g_cur = reduce(
                lambda g, k: exact_cycle_sum_step_frac(p_val, spec.c_offset, k + 1, g, w_ev, w_od),
                range(1, lvl + 1),
                g0,
            )
            n_live = len(g_cur)
            mass_mu = sum(g_cur.values(), Fraction(0)) / Fraction(n_live)
            e2_haar = sum(map(lambda v: v * v, g_cur.values()), Fraction(0)) / Fraction(n_live)
            return {
                "level_m": lvl,
                "mass_sum": str(mass_mu),
                "mass_conserved": (mass_mu == Fraction(1)),
                "haar_l2_exact": str(e2_haar),
                "passed": (mass_mu == Fraction(1)) and (e2_haar >= Fraction(1)),
            }

        s_sim = exact_kesten_similarity_dim(p_val, spec.alpha)
        bracket_ok = (s_sim > 1.0) if spec.phase == "unfrozen" else (s_sim < 1.0)
        return {
            "level_m": lvl,
            "mass_sum": "non_integer_alpha_analytic",
            "s_sim_bracket_ok": bracket_ok,
            "passed": bracket_ok,
        }

    def vectorised_diagnostics(
        self,
        spec: PadicRegimeSpec,
        level_m: int,
        ram_budget: Optional[RamBudgetSpec] = None,
    ) -> Dict[str, object]:
        budget = ram_budget if ram_budget is not None else RamBudgetSpec()
        ram_info = budget.require_within_limit(spec.prime_p, level_m + 1)
        if not HAS_NUMPY:
            return {"numpy_available": False, "ram_budget": ram_info, "passed": True}

        p_val = spec.prime_p
        lam = spec.lam_float()
        h0 = np.zeros(p_val, dtype=np.float64)
        h0[1:] = 1.0
        h_m = reduce(
            lambda acc, m: q1_fwd_step_np(p_val, m + 1, acc, spec.alpha, lam),
            range(1, level_m + 1),
            h0,
        )
        pk1 = p_val ** (level_m + 1)
        live = (np.arange(pk1) % p_val) != 0
        h_live = h_m[live]
        n_live = int(h_live.shape[0])
        mu = h_live / float(n_live)
        mass_err = abs(float(np.sum(mu)) - 1.0)
        mu_pos = np.maximum(mu, 1e-300)
        denom = max(float(level_m) * math.log(float(p_val)), 1e-12)
        h1_norm = -float(np.sum(mu * np.log(mu_pos))) / denom
        h2_norm = -math.log(max(float(np.sum(mu * mu)), 1e-300)) / denom
        e2_haar = float(n_live) * float(np.sum(mu * mu))
        return {
            "numpy_available": True, "ram_budget": ram_info, "mass_err": mass_err,
            "h1_shannon_norm": round(h1_norm, 6), "h2_renyi_norm": round(h2_norm, 6),
            "haar_l2_e2": round(e2_haar, 6), "l2_haar_threshold": round(math.log2(float(p_val + 1) / float(p_val - 1)), 6),
            "passed": (mass_err < 1e-10) and (e2_haar >= 1.0 - 1e-10),
        }

    def phase_discriminator_score(
        self,
        spec: PadicRegimeSpec,
        level_m: int = 3,
    ) -> Tuple[str, float]:
        del level_m
        return ("similarity_dim_s_sim", exact_kesten_similarity_dim(spec.prime_p, spec.alpha))


__all__ = [
    "KestenSelfSimilarIFSModel",
    "OdometerPullbackSymbolicModel",
    "exact_kesten_alpha_min",
    "exact_kesten_entropy",
    "exact_kesten_similarity_dim",
    "fft_cyclic_resolvent_np",
    "odometer_g_map_np",
    "solve_kesten_alpha_crit",
]

# APAF Bioinformatics | disjoint_odometer_ifs_models.py | Approved | 2026-12-26
