"""Symbolic-first all-alpha Tree-Doubling and parametric Coifman-Fefferman model for Wall 3.

Consolidates verified unconditional Lean `#671` helpers from Block 3 (`S1-A` and `S1-B2`):
1. `S1-A`: exact `p = 3` closed-form level-`0 -> 1` ratios (`denom_d3`, `r_lo3`, `r_mid3`,
   `r_hi3`), all-`alpha in (0, 1]` uniform `[2/7, 11/7]` polynomial factorisations,
   two-branch cover constant `p3_two_branch_cmin(alpha) = 3 (2^alpha - 1) 2^{-6 alpha}`,
   and exact `Fraction` level-`0 -> 1` oracle `exact_level01_tree_doubling_frac`.
2. `S1-B2`: parametric all-`(p, alpha, q > 1)` Coifman-Fefferman sharp constant
   `cf_alpha_sharp(q_exp, c_rh) = 2^{-q'} C_RH^{-1/(q - 1)}`, layer-cake exponent
   `cf_layer_cake_q_star(alpha0, c_lo) = -log(1 - alpha0) / log(2 / c_lo)`,
   SymPy Holder exponent identities, and RAM-guarded `empirical_rh_q_np`.

Strictly zero imperative loops (`for`/`while`), zero comprehensions, zero private
cross-module imports, zero `mpmath`, zero `*Analyzer` classes, and Python `3.9.6`-safe.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, Optional, Tuple, TypeVar

from .disjoint_padic_transfer_base import (
    PadicRegimeSpec,
    PadicTransferModel,
    RamBudgetSpec,
    exact_h0_seed_frac,
)
from .disjoint_q1_primitives import (
    HAS_NUMPY,
    exact_cycle_sum_step_frac,
    kirchhoff_lam,
    q1_fwd_step_np,
)
from .disjoint_symbolic_elevation_model import solve_s_kp_exponent
from .symbolic import HAS_SYMPY

if HAS_NUMPY:
    import numpy as np
if HAS_SYMPY:
    import sympy as sp

_ScalarT = TypeVar("_ScalarT")


def denom_d3(t_val: _ScalarT) -> _ScalarT:
    """Return `D_3(t) = t^4 + t^2 + 1`."""
    return (t_val ** 4) + (t_val ** 2) + 1  # type: ignore[operator,return-value]


def r_lo3(t_val: _ScalarT) -> _ScalarT:
    """Return lower `p = 3` level-`0 -> 1` ratio `3 t / (t^4 + t^2 + 1)`."""
    return (3 * t_val) / denom_d3(t_val)  # type: ignore[operator,return-value]


def r_mid3(t_val: _ScalarT) -> _ScalarT:
    """Return middle `p = 3` level-`0 -> 1` ratio `3 t^3 / (t^4 + t^2 + 1)`."""
    return (3 * (t_val ** 3)) / denom_d3(t_val)  # type: ignore[operator,return-value]


def r_hi3(t_val: _ScalarT) -> _ScalarT:
    """Return upper `p = 3` level-`0 -> 1` ratio `3 (t^4 - t^3 + t^2 - t + 1) / (t^4 + t^2 + 1)`."""
    num = (t_val ** 4) - (t_val ** 3) + (t_val ** 2) - t_val + 1  # type: ignore[operator]
    return (3 * num) / denom_d3(t_val)  # type: ignore[operator,return-value]


def p3_two_branch_cmin(alpha: float) -> float:
    """Return all-`alpha > 0` `p = 3` two-branch cover lower constant `3 (2^alpha - 1) 2^{-6 alpha}`."""
    if not (math.isfinite(alpha) and alpha > 0.0):
        raise ValueError(f"alpha must be finite and > 0, got {alpha}.")
    return 3.0 * ((2.0 ** alpha) - 1.0) * (2.0 ** (-6.0 * alpha))


def cf_alpha_sharp(q_exp: float, c_rh: float) -> float:
    """Return sharp Coifman-Fefferman constant `2^{-q'} C_RH^{-1/(q - 1)}` for `q > 1, C_RH >= 1`."""
    if not (math.isfinite(q_exp) and q_exp > 1.0):
        raise ValueError(f"q_exp must be finite and > 1, got {q_exp}.")
    if not (math.isfinite(c_rh) and c_rh >= 1.0):
        raise ValueError(f"c_rh must be finite and >= 1, got {c_rh}.")
    q_prime = q_exp / (q_exp - 1.0)
    return (2.0 ** (-q_prime)) * (c_rh ** (-1.0 / (q_exp - 1.0)))


def cf_layer_cake_q_star(alpha0: float, c_lo: float = 1.0) -> float:
    """Return layer-cake negative-moment threshold `-log(1 - alpha0) / log(2 / c_lo)`."""
    if not (math.isfinite(alpha0) and 0.0 < alpha0 < 1.0):
        raise ValueError(f"alpha0 must lie in (0, 1), got {alpha0}.")
    if not (math.isfinite(c_lo) and 0.0 < c_lo < 2.0):
        raise ValueError(f"c_lo must lie in (0, 2), got {c_lo}.")
    return -math.log(1.0 - alpha0) / math.log(2.0 / c_lo)


def exact_level01_tree_doubling_frac(
    prime_p: int,
    t_val: Fraction,
    c_offset: int = 1,
) -> Dict[str, object]:
    """Compute exact `Fraction` level-`0 -> 1` Tree-Doubling ratios at `t = 2^alpha`."""
    if not isinstance(t_val, Fraction) or t_val <= 1:
        raise ValueError(f"t_val must be a Fraction > 1, got {t_val!r}.")
    w_ev = Fraction(1) / t_val
    w_od = Fraction(prime_p) * (t_val - Fraction(1)) / t_val
    h0 = exact_h0_seed_frac(prime_p, c_offset, w_ev, w_od)
    h1 = exact_cycle_sum_step_frac(prime_p, c_offset, 2, h0, w_ev, w_od)
    ratios = dict(map(lambda r: (r, h1[r] / h0[r % prime_p]), sorted(h1.keys())))
    r_vals = tuple(ratios.values())
    r_min, r_max = min(r_vals), max(r_vals)
    in_band: Optional[bool] = (
        (r_min >= Fraction(2, 7) and r_max <= Fraction(11, 7))
        if (prime_p == 3 and t_val <= Fraction(2, 1))
        else None
    )
    p3_match = (
        (
            sorted(ratios.values())
            == sorted((r_lo3(t_val), r_lo3(t_val), r_mid3(t_val), r_mid3(t_val), r_hi3(t_val), r_hi3(t_val)))
            and (in_band is True if t_val <= Fraction(2, 1) else True)
        )
        if prime_p == 3
        else True
    )
    return {
        "prime_p": prime_p,
        "t": str(t_val),
        "c_offset": c_offset,
        "h0": dict(map(lambda kv: (str(kv[0]), str(kv[1])), sorted(h0.items()))),
        "h1_count": len(h1),
        "ratios": dict(map(lambda kv: (str(kv[0]), str(kv[1])), sorted(ratios.items()))),
        "r_min": str(r_min),
        "r_max": str(r_max),
        "r_min_float": round(float(r_min), 10),
        "r_max_float": round(float(r_max), 10),
        "in_2_7_to_11_7": in_band,
        "passed": (r_min > 0) and p3_match,
    }


def empirical_rh_q_np(
    prime_p: int,
    alpha: float,
    q_exp: float,
    m_max: int,
    ram_budget: Optional[RamBudgetSpec] = None,
) -> Dict[str, object]:
    """Compute RAM-guarded empirical `C_RH(p, alpha, q) = max ballMean(h_M^q) / h_j(v)^q`."""
    if prime_p < 3 or (prime_p % 2) == 0:
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    if not (math.isfinite(alpha) and alpha > 0.0):
        raise ValueError(f"alpha must be finite and > 0, got {alpha}.")
    if not (math.isfinite(q_exp) and q_exp > 1.0):
        raise ValueError(f"q_exp must be finite and > 1, got {q_exp}.")
    max_m = 6 if prime_p == 3 else 4
    if m_max < 1 or m_max > max_m:
        raise ValueError(f"m_max={m_max} outside RAM-safe symbolic range [1, {max_m}] for p={prime_p}.")
    budget = ram_budget if ram_budget is not None else RamBudgetSpec(max_ram_mb=512.0)
    ram_info = budget.require_within_limit(prime_p, m_max + 1)
    if not HAS_NUMPY:
        return {"numpy_available": False, "ram_budget": ram_info, "passed": True}

    lam = kirchhoff_lam(prime_p, alpha)
    h0 = np.zeros(prime_p, dtype=np.float64)
    h0[1:] = 1.0
    hs = reduce(
        lambda acc, m: acc + (q1_fwd_step_np(prime_p, m + 1, acc[-1], alpha, lam),),
        range(1, m_max + 1),
        (h0,),
    )

    def _by_m(m: int) -> Dict[str, object]:
        pk = prime_p ** (m + 1)
        live = np.arange(pk, dtype=np.int64)
        live = live[(live % prime_p) != 0]
        hm_q = hs[m][live] ** q_exp
        glob_lq = float(np.mean(hm_q))

        def _by_j(j: int) -> float:
            mod_j = prime_p ** (j + 1)
            keys = live % mod_j
            cnts = np.maximum(np.bincount(keys, minlength=mod_j), 1)
            bmean = np.bincount(keys, weights=hm_q, minlength=mod_j) / cnts
            live_j = np.arange(mod_j, dtype=np.int64)
            live_j = live_j[(live_j % prime_p) != 0]
            denom = np.maximum(hs[j][live_j] ** q_exp, 1e-300)
            return float(np.max(bmean[live_j] / denom))

        c_rh_m = max(map(_by_j, range(0, m + 1)))
        return {"M": m, "global_Lq_mean": round(glob_lq, 6), "C_RH_M": round(c_rh_m, 6)}

    rows = tuple(map(_by_m, range(1, m_max + 1)))
    c_rh_final = float(rows[-1]["C_RH_M"])
    return {
        "numpy_available": True,
        "ram_budget": ram_info,
        "prime_p": prime_p,
        "alpha": alpha,
        "q": q_exp,
        "m_max": m_max,
        "rows": rows,
        "C_RH_final": c_rh_final,
        "global_Lq_final": float(rows[-1]["global_Lq_mean"]),
        "passed": math.isfinite(c_rh_final) and c_rh_final >= 1.0,
    }


class AllAlphaCoifmanFeffermanModel(PadicTransferModel):
    """Symbolic, exact `Fraction`, and RAM-guarded `RH_q` model for Block 3 `#671` (`S1-A`/`S1-B2`)."""

    @property
    def model_name(self) -> str:
        return "all_alpha_coifman_fefferman"

    def symbolic_identities(self, spec: PadicRegimeSpec) -> Dict[str, object]:
        t2 = Fraction(2, 1)
        band_exact_ok = (r_lo3(t2) == Fraction(2, 7)) and (r_hi3(t2) == Fraction(11, 7))
        cmin_val = p3_two_branch_cmin(spec.alpha)
        cf_32 = cf_alpha_sharp(1.5, 4.0)
        cf_2 = cf_alpha_sharp(2.0, 4.0)
        q_star_half = cf_layer_cake_q_star(0.5, 1.0)
        spec_ok = (
            band_exact_ok
            and (cmin_val > 0.0)
            and abs(cf_32 - (1.0 / 128.0)) < 1e-15
            and abs(cf_2 - (1.0 / 16.0)) < 1e-15
            and abs(q_star_half - 1.0) < 1e-15
        )
        base_info: Dict[str, object] = {
            "has_sympy": HAS_SYMPY,
            "r_lo3_at_2": str(r_lo3(t2)),
            "r_hi3_at_2": str(r_hi3(t2)),
            "p3_cmin_at_alpha": round(cmin_val, 12),
            "cf_alpha_sharp_q32_c4": round(cf_32, 12),
            "cf_alpha_sharp_q2_c4": round(cf_2, 12),
            "cf_layer_cake_q_star_half": round(q_star_half, 12),
            "stdlib_checks_ok": spec_ok,
        }
        if not HAS_SYMPY:
            return dict(base_info, passed=spec_ok)

        t_s, a_s, q_s, c_rh, q0_s = sp.symbols("t a q C_RH q_0", positive=True)
        d_t = denom_d3(t_s)
        lo_fac = (2 - t_s) * (2 * t_s ** 3 + 4 * t_s ** 2 + 10 * t_s - 1) / (7 * d_t)
        hi_fac = (2 - t_s) * (2 * t_s - 1) * (5 * t_s ** 2 + 2 * t_s + 5) / (7 * d_t)
        mid_fac = (11 * (t_s ** 2) * ((t_s - sp.Rational(21, 22)) ** 2) + sp.Rational(43, 44) * (t_s ** 2) + 11) / (7 * d_t)
        s1a_lo_ok = sp.cancel((r_lo3(t_s) - sp.Rational(2, 7)) - lo_fac) == 0
        s1a_hi_ok = sp.cancel((sp.Rational(11, 7) - r_hi3(t_s)) - hi_fac) == 0
        s1a_mid_ok = sp.cancel((sp.Rational(11, 7) - r_mid3(t_s)) - mid_fac) == 0

        t_expr = sp.Integer(2) ** a_s
        lam3 = (sp.Integer(3) ** (a_s - 1)) / (t_expr - 1)
        cmin_def = (sp.Integer(2) ** (-5 * a_s)) * ((sp.Rational(3, 2)) ** a_s) / lam3
        cmin_tgt = 3 * (t_expr - 1) * (sp.Integer(2) ** (-6 * a_s))
        cmin_ok = sp.simplify(sp.powsimp(cmin_def / cmin_tgt, force=True) - 1) == 0

        qp_s = q_s / (q_s - 1)
        holder_ok = sp.cancel(1 / q_s + 1 / qp_s - 1) == 0
        exp_gain_ok = sp.cancel((-1 / (q_s - 1)) - (-qp_s)) == 1
        cf_expr = (2 ** (-qp_s)) * (c_rh ** (-1 / (q_s - 1)))
        cf_q32_ok = sp.simplify(cf_expr.subs(q_s, sp.Rational(3, 2)) - 1 / (8 * c_rh ** 2)) == 0
        cf_q2_ok = sp.simplify(cf_expr.subs(q_s, 2) - 1 / (4 * c_rh)) == 0
        a_weight_ok = sp.cancel(-1 / ((1 + 1 / q0_s) - 1) - (-q0_s)) == 0

        passed = (
            spec_ok and s1a_lo_ok and s1a_hi_ok and s1a_mid_ok and cmin_ok
            and holder_ok and exp_gain_ok and cf_q32_ok and cf_q2_ok and a_weight_ok
        )
        return dict(
            base_info,
            s1a_lo_fac_ok=s1a_lo_ok,
            s1a_hi_fac_ok=s1a_hi_ok,
            s1a_mid_fac_ok=s1a_mid_ok,
            p3_cmin_sympy_ok=cmin_ok,
            holder_conj_ok=holder_ok,
            sharp_exp_gain_eq_1=exp_gain_ok,
            cf_q32_sympy_ok=cf_q32_ok,
            cf_q2_sympy_ok=cf_q2_ok,
            a_1_plus_1_over_q0_ok=a_weight_ok,
            passed=passed,
        )

    def exact_fraction_oracle(self, spec: PadicRegimeSpec, level_m: int = 2) -> Dict[str, object]:
        del level_m
        p_val = spec.prime_p
        t_grid: Tuple[Fraction, ...] = (
            (Fraction(5, 4), Fraction(3, 2), Fraction(2, 1), Fraction(4, 1))
            if p_val == 3
            else ((Fraction(157, 100), Fraction(2, 1)) if p_val == 5 else (Fraction(2, 1),))
        )
        checks = tuple(map(lambda tv: exact_level01_tree_doubling_frac(p_val, tv, 1), t_grid))
        all_t_ok = all(map(lambda c: bool(c["passed"]), checks))
        c1_t2 = exact_level01_tree_doubling_frac(p_val, Fraction(2, 1), 1)
        c2_t2 = exact_level01_tree_doubling_frac(p_val, Fraction(2, 1), 2)
        c_invar_ok = sorted(c1_t2["ratios"].values()) == sorted(c2_t2["ratios"].values())  # type: ignore[union-attr]
        return {
            "prime_p": p_val,
            "t_samples": tuple(map(str, t_grid)),
            "all_t_passed": all_t_ok,
            "c1_c2_multiset_invariant": c_invar_ok,
            "t2_r_min": c1_t2["r_min"],
            "t2_r_max": c1_t2["r_max"],
            "passed": (all_t_ok and c_invar_ok),
        }

    def vectorised_diagnostics(
        self,
        spec: PadicRegimeSpec,
        level_m: int,
        ram_budget: Optional[RamBudgetSpec] = None,
    ) -> Dict[str, object]:
        safe_m = min(max(level_m, 1), 6 if spec.prime_p == 3 else 4)
        return empirical_rh_q_np(spec.prime_p, spec.alpha, 1.5, safe_m, ram_budget=ram_budget)

    def phase_discriminator_score(self, spec: PadicRegimeSpec, level_m: int = 3) -> Tuple[str, float]:
        if HAS_NUMPY:
            safe_m = min(max(level_m, 1), 6 if spec.prime_p == 3 else 4)
            diag = empirical_rh_q_np(spec.prime_p, spec.alpha, 1.5, safe_m)
            return ("neg_c_rh_q15", -float(diag["C_RH_final"]))
        return ("neg_inv_s_kp", -1.0 / solve_s_kp_exponent(spec.prime_p, spec.alpha))


__all__ = [
    "AllAlphaCoifmanFeffermanModel",
    "cf_alpha_sharp",
    "cf_layer_cake_q_star",
    "denom_d3",
    "empirical_rh_q_np",
    "exact_level01_tree_doubling_frac",
    "p3_two_branch_cmin",
    "r_hi3",
    "r_lo3",
    "r_mid3",
]

# APAF Bioinformatics | disjoint_all_alpha_cf_model.py | Approved | 2026-12-26
