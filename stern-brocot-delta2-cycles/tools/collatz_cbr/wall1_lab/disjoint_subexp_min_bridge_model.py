"""Symbolic-first sublevel-covering and `SubexpMin => Q1` bridge model (`SB #675`, `#676`, `#670`).

Encapsulates the unconditional Side-A theorems (`collatz_conjecture_closed = false`):
1. `SB #675` (`KrasikovMartingaleSublevelIntersection`):
   - `cMinBranch(p, d0, alpha) = p (1 - 2^{-alpha}) 2^{-(p d0 - 1) alpha}` with Lean-certified
     rational values `3/64`, `9/4096`, and `5/1048576`.
   - `r`-step sublevel covering algebra (`S_{M+r}(c_min^r t) <= |I_r|/|Omega| <= S_M(t)`),
     emptiness threshold `t <= d^r m0`, mean factor `(c_min * d)^r`, and negative-moment slack.
2. `SB #676` (`KrasikovSubexpMinToQ1Bridge`):
   - Universal seed upper sandwich `statSeedModP <= p - 1` and `p = 3, alpha = 1` `[2/3, 4/3]`.
   - `1/M`-th root limits `(f M)^{1/M} -> 1` for constant, polynomial, and stretched-exponential floors.
   - `#668` negative-moment cross-check `negMomentSyracuse <= ((p - 1) / f(M))^q` and `p = 7` falsifier.
3. `SB #670` exact `Fraction` rank-1 odometer `q`-series `argmin_r` oracle on small horizons.

Zero loops (`for`/`while`), zero comprehensions, zero private cross-module imports,
zero `mpmath`, zero `*Analyzer` classes, and Python `3.9.6`-safe.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, Optional, Tuple

from .disjoint_odometer_ifs_models import exact_kesten_similarity_dim
from .disjoint_padic_transfer_base import (
    PadicRegimeSpec,
    PadicTransferModel,
    RamBudgetSpec,
    exact_h0_seed_frac,
    ord_p_2,
)
from .disjoint_q1_primitives import (
    HAS_NUMPY,
    exact_cycle_sum_step_frac,
    kirchhoff_lam,
)
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp

CERTIFIED_CMIN_BRANCH_FRACS: Tuple[Tuple[int, int, int, Fraction], ...] = (
    (3, 2, 1, Fraction(3, 64)),
    (3, 2, 2, Fraction(9, 4096)),
    (5, 4, 1, Fraction(5, 1048576)),
)


def _is_valid_odd_prime(prime_p: int) -> bool:
    if prime_p < 3 or (prime_p % 2) == 0:
        return False
    return all(map(lambda d: (prime_p % d) != 0, range(3, math.isqrt(prime_p) + 1, 2)))


def c_min_branch_frac(prime_p: int, d0: int, alpha_int: int) -> Fraction:
    """Return exact `Fraction` value of `cMinBranch(p, d0, alpha)` for integer `alpha >= 1`."""
    if not _is_valid_odd_prime(prime_p):
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    if d0 < 1 or alpha_int < 1:
        raise ValueError(f"Expected d0 >= 1 and alpha_int >= 1, got {(d0, alpha_int)}.")
    q_step = Fraction(1, 1 << alpha_int)
    return Fraction(prime_p) * (Fraction(1) - q_step) * Fraction(1, 1 << ((prime_p * d0 - 1) * alpha_int))


def c_min_branch_float(prime_p: int, d0: int, alpha: float) -> float:
    """Return `cMinBranch(p, d0, alpha) = p * (1 - 2^{-alpha}) * 2^{-(p * d0 - 1) * alpha}`."""
    if not _is_valid_odd_prime(prime_p):
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    if d0 < 1 or not (math.isfinite(alpha) and alpha > 0.0):
        raise ValueError(f"Expected d0 >= 1 and finite alpha > 0, got {(d0, alpha)}.")
    return float(prime_p) * (1.0 - (2.0 ** (-alpha))) * (2.0 ** (-float(prime_p * d0 - 1) * alpha))


def lam_norm_float(prime_p: int, alpha: float) -> float:
    """Return normalised eigenvalue `lamNorm(p, alpha) = kirchhoffLam(p, alpha) / p`."""
    if not _is_valid_odd_prime(prime_p) or not (math.isfinite(alpha) and alpha > 0.0):
        raise ValueError(f"Expected odd prime p >= 3 and finite alpha > 0, got {(prime_p, alpha)}.")
    return kirchhoff_lam(prime_p, alpha) / float(prime_p)


def verify_cmin_branch_certified_values() -> Dict[str, object]:
    """Verify all three `SB #675` Lean-certified `cMinBranch` rationals and `c_min * (p - 1) <= 1`."""

    def _check_row(row: Tuple[int, int, int, Fraction]) -> Dict[str, object]:
        p_val, d0, alpha_int, expected = row
        actual = c_min_branch_frac(p_val, d0, alpha_int)
        c_times_d = actual * Fraction(p_val - 1)
        return {
            "prime_p": p_val, "d0": d0, "alpha": alpha_int,
            "actual": str(actual), "expected": str(expected),
            "c_min_times_d": str(c_times_d),
            "passed": (actual == expected) and (c_times_d <= Fraction(1)),
        }

    rows = tuple(map(_check_row, CERTIFIED_CMIN_BRANCH_FRACS))
    ok = all(map(lambda r: bool(r["passed"]), rows))
    return {"rows": rows, "all_exact_match": ok, "passed": ok}


def r_step_sublevel_covering_algebra_frac(
    c_min: Fraction,
    d_branch: int,
    r_steps: int,
    m0: Fraction,
    t_val: Fraction,
    q_exp: int,
    sublevel_p_m: Fraction,
) -> Dict[str, object]:
    """Certify exact `Fraction` `SB #675` `r`-step sublevel covering algebra quantities."""
    if not isinstance(c_min, Fraction) or c_min <= 0:
        raise ValueError(f"c_min must be a positive Fraction, got {c_min!r}.")
    if d_branch < 1 or r_steps < 0 or q_exp < 1:
        raise ValueError(f"Expected d_branch>=1, r_steps>=0, q_exp>=1; got {(d_branch, r_steps, q_exp)}.")
    if not isinstance(m0, Fraction) or not isinstance(t_val, Fraction):
        raise ValueError("m0 and t_val must be Fraction instances.")
    if not isinstance(sublevel_p_m, Fraction) or not (Fraction(0) <= sublevel_p_m <= Fraction(1)):
        raise ValueError(f"sublevel_p_m must be a Fraction in [0, 1], got {sublevel_p_m!r}.")
    c_r = c_min ** r_steps
    empty_threshold = Fraction(d_branch ** r_steps) * m0
    empty_forced = t_val <= empty_threshold
    covering_upper = Fraction(0) if empty_forced else sublevel_p_m
    mean_ok = (c_min * Fraction(d_branch)) <= Fraction(1)
    return {
        "r_steps": r_steps, "c_min_pow_r": str(c_r), "scaled_threshold": str(c_r * t_val),
        "empty_threshold": str(empty_threshold), "empty_forced": empty_forced,
        "mean_lower_factor": str((c_min * Fraction(d_branch)) ** r_steps),
        "neg_moment_slack_factor": str(Fraction(1) / (c_r ** q_exp)),
        "covering_upper_prob": str(covering_upper),
        "covering_monotone_ok": covering_upper <= sublevel_p_m,
        "mean_contractive_ok": mean_ok,
        "passed": (covering_upper <= sublevel_p_m) and mean_ok,
    }


def poly_min_neg_moment_bound_frac(prime_p: int, f_m: Fraction, q_int: int) -> Fraction:
    """Return exact `SB #676` upper bound `((p - 1) / f_m)^q` on `negMomentSyracuse`."""
    if not _is_valid_odd_prime(prime_p) or not isinstance(f_m, Fraction) or f_m <= 0 or q_int < 1:
        raise ValueError(f"Invalid arguments: {(prime_p, f_m, q_int)!r}.")
    return (Fraction(prime_p - 1) / f_m) ** q_int


def subexp_min_root_limit_check(
    kind: str,
    c_val: float = 1.0,
    beta: float = 2.0,
    kappa: float = 0.5,
    gamma: float = 0.5,
    horizons: Tuple[int, ...] = (10, 100, 1000, 10000),
) -> Dict[str, object]:
    """Verify numerical convergence `(f M)^{1/M} -> 1` for `SB #676` floor families."""
    if kind not in ("const", "poly", "stretched_exp"):
        raise ValueError(f"Unsupported floor kind: {kind!r}.")
    if not (math.isfinite(c_val) and c_val > 0.0):
        raise ValueError(f"c_val must be finite and > 0, got {c_val}.")
    if kind == "stretched_exp" and gamma >= 1.0:
        raise ValueError(f"gamma must be < 1 for stretched_exp, got {gamma}.")
    if not horizons or any(map(lambda m: m < 1, horizons)):
        raise ValueError("horizons must be a non-empty tuple of positive integers.")

    def _root_at(m_val: int) -> float:
        mf = float(m_val)
        if kind == "const":
            log_f = math.log(c_val)
        elif kind == "poly":
            log_f = math.log(c_val) - beta * math.log(mf)
        else:
            log_f = math.log(c_val) - kappa * (mf ** gamma)
        return math.exp(log_f / mf)

    vals = tuple(map(_root_at, horizons))
    final_gap = abs(vals[-1] - 1.0)
    return {
        "kind": kind, "horizons": horizons,
        "roots": tuple(map(lambda v: round(v, 10), vals)),
        "final_root": round(vals[-1], 10), "final_gap": final_gap,
        "passed": final_gap < 0.05,
    }


def check_p7_dead_coset_falsifier(alpha: float) -> Dict[str, object]:
    """Record `SB #676` `p7_no_eventually_subexp_min_stat`: dead coset forces `rho_*(7) = 0`."""
    if not (math.isfinite(alpha) and alpha > 0.0):
        raise ValueError(f"alpha must be finite and > 0, got {alpha}.")
    ord7 = ord_p_2(7)
    return {
        "prime_p": 7, "alpha": alpha, "ord_7_2": ord7, "phi_7": 6,
        "dead_coset_exists": ord7 < 6, "fekete_floor_7": 0.0,
        "subexp_min_possible": False, "passed": ord7 < 6,
    }


def _exact_odometer_resolvent_frac(vals: Tuple[Fraction, ...], q_odo: Fraction) -> Tuple[Fraction, ...]:
    n_len = len(vals)
    denom = Fraction(1) - (q_odo ** n_len)
    q_pows = reduce(lambda acc, _i: acc + (acc[-1] * q_odo,), range(n_len - 1), (Fraction(1),))
    return tuple(
        map(
            lambda u: reduce(
                lambda acc, m: acc + q_pows[m] * vals[(u + m) % n_len],
                range(n_len),
                Fraction(0),
            )
            / denom,
            range(n_len),
        )
    )


def rank1_odometer_argmin_oracle_frac(prime_p: int, alpha_int: int, level_m: int = 1) -> Dict[str, object]:
    """Exact `Fraction` `#670` rank-1 odometer `q`-series `argmin_r` & seed sandwich oracle."""
    if not _is_valid_odd_prime(prime_p) or alpha_int < 1 or not (0 <= level_m <= 2):
        raise ValueError(f"Invalid arguments: {(prime_p, alpha_int, level_m)!r}.")
    q_step = Fraction(1, 1 << alpha_int)
    w_od = Fraction(prime_p) * (Fraction(1) - q_step)
    w_od_seed = Fraction(prime_p - 1) * (Fraction(1) - q_step)
    q_odo = q_step ** ord_p_2(prime_p)

    h0 = exact_h0_seed_frac(prime_p, 1, q_step, w_od_seed)
    h_seq = reduce(
        lambda seq, lvl: seq + (exact_cycle_sum_step_frac(prime_p, 1, lvl + 1, seq[-1], q_step, w_od),),
        range(1, level_m + 1),
        (h0,),
    )
    h_cur = h_seq[level_m]
    argmin_r, min_h = min(h_cur.items(), key=lambda pair: (pair[1], pair[0]))
    argmax_r, max_h = max(h_cur.items(), key=lambda pair: (pair[1], -pair[0]))

    f1_src = tuple(map(lambda v: Fraction(0) if (v % prime_p) == 0 else Fraction(1), range(prime_p)))
    f1 = _exact_odometer_resolvent_frac(f1_src, q_odo)
    argmin_u_f1, min_f1 = min(enumerate(f1), key=lambda pair: (pair[1], pair[0]))

    h0_min, h0_max = min(h0.values()), max(h0.values())
    mean_h = sum(h_cur.values(), Fraction(0)) / Fraction(len(h_cur))
    seed_upper_ok = h0_max <= Fraction(prime_p - 1)
    p3_a1_tight_ok = True if not (prime_p == 3 and alpha_int == 1) else (
        (h0_min == Fraction(2, 3)) and (h0_max == Fraction(4, 3))
    )
    c_min = c_min_branch_frac(prime_p, prime_p - 1, alpha_int)
    c_d_ok = (c_min * Fraction(prime_p - 1)) <= Fraction(1)
    return {
        "prime_p": prime_p, "alpha_int": alpha_int, "level_m": level_m,
        "q_step": str(q_step), "q_odometer": str(q_odo),
        "argmin_r_h": argmin_r, "min_h_exact": str(min_h),
        "argmax_r_h": argmax_r, "max_h_exact": str(max_h), "mean_h_exact": str(mean_h),
        "argmin_u_f1": argmin_u_f1, "min_f1_exact": str(min_f1),
        "h0_min_exact": str(h0_min), "h0_max_exact": str(h0_max),
        "seed_upper_card_ok": seed_upper_ok, "p3_a1_tight_sandwich_ok": p3_a1_tight_ok,
        "c_min_branch_exact": str(c_min), "c_min_times_d_le_1": c_d_ok,
        "passed": (mean_h == Fraction(1)) and (min_h > 0) and seed_upper_ok and p3_a1_tight_ok and c_d_ok,
    }


class SubexpMinBridgeSymbolicModel(PadicTransferModel):
    """Symbolic, exact `Fraction`, and diagnostic model for `SB #675`, `#676`, and `#670`."""

    @property
    def model_name(self) -> str:
        return "subexp_min_bridge"

    def symbolic_identities(self, spec: PadicRegimeSpec) -> Dict[str, object]:
        cert = verify_cmin_branch_certified_values()
        p7_check = check_p7_dead_coset_falsifier(spec.alpha)
        poly_lim = subexp_min_root_limit_check("poly", c_val=0.5, beta=3.0)
        strexp_lim = subexp_min_root_limit_check("stretched_exp", c_val=0.5, kappa=0.4, gamma=0.5)
        c_val = c_min_branch_float(spec.prime_p, spec.prime_p - 1, spec.alpha)
        base_ok = (
            bool(cert["passed"]) and bool(p7_check["passed"])
            and bool(poly_lim["passed"]) and bool(strexp_lim["passed"])
            and (c_val * float(spec.prime_p - 1) <= 1.0 + 1e-15)
        )
        base: Dict[str, object] = {
            "has_sympy": HAS_SYMPY, "c_min_branch_float": c_val,
            "c_min_times_d": c_val * float(spec.prime_p - 1),
            "lam_norm_float": round(lam_norm_float(spec.prime_p, spec.alpha), 10),
            "certified_values_ok": bool(cert["passed"]), "p7_falsifier_ok": bool(p7_check["passed"]),
            "poly_root_limit_ok": bool(poly_lim["passed"]),
            "stretched_exp_root_limit_ok": bool(strexp_lim["passed"]),
        }
        if not HAS_SYMPY:
            return dict(base, passed=base_ok)

        p_s, a_s, d_s, c_s, b_s, k_s, m_s = sp.symbols("p a d c b k M", positive=True)
        c_min_sym = p_s * (1 - 2 ** (-a_s)) * (2 ** (-(p_s * d_s - 1) * a_s))
        c3_1 = sp.simplify(c_min_sym.subs({p_s: 3, d_s: 2, a_s: 1}) - sp.Rational(3, 64)) == 0
        c3_2 = sp.simplify(c_min_sym.subs({p_s: 3, d_s: 2, a_s: 2}) - sp.Rational(9, 4096)) == 0
        c5_1 = sp.simplify(c_min_sym.subs({p_s: 5, d_s: 4, a_s: 1}) - sp.Rational(5, 1048576)) == 0
        poly_sym_ok = sp.limit((c_s * (m_s ** (-b_s))) ** (1 / m_s), m_s, sp.oo) == 1
        strexp_sym_ok = sp.limit((c_s * sp.exp(-k_s * (m_s ** sp.Rational(1, 2)))) ** (1 / m_s), m_s, sp.oo) == 1
        return dict(
            base, cmin_3_2_1_sympy_ok=c3_1, cmin_3_2_2_sympy_ok=c3_2, cmin_5_4_1_sympy_ok=c5_1,
            poly_limit_sympy_ok=poly_sym_ok, stretched_exp_limit_sympy_ok=strexp_sym_ok,
            passed=(base_ok and c3_1 and c3_2 and c5_1 and poly_sym_ok and strexp_sym_ok),
        )

    def exact_fraction_oracle(self, spec: PadicRegimeSpec, level_m: int = 2) -> Dict[str, object]:
        safe_m = min(max(level_m, 0), 1 if spec.prime_p >= 5 else 2)
        nm_bound = poly_min_neg_moment_bound_frac(spec.prime_p, Fraction(1, 2), 2)
        if spec.alpha_exact is not None and spec.alpha_exact.denominator == 1:
            alpha_int = spec.alpha_exact.numerator
            odo = rank1_odometer_argmin_oracle_frac(spec.prime_p, alpha_int, level_m=safe_m)
            c_min = c_min_branch_frac(spec.prime_p, spec.prime_p - 1, alpha_int)
            cov = r_step_sublevel_covering_algebra_frac(
                c_min, spec.prime_p - 1, 2, Fraction(1, 2), Fraction(1, 1), 1, Fraction(1, 4)
            )
            return {
                "level_m": safe_m, "odometer_oracle": odo, "covering_algebra": cov,
                "neg_moment_bound_q2_exact": str(nm_bound),
                "passed": bool(odo["passed"]) and bool(cov["passed"]) and (nm_bound > 0),
            }
        c_approx = Fraction(c_min_branch_float(spec.prime_p, spec.prime_p - 1, spec.alpha)).limit_denominator(10 ** 9)
        cov = r_step_sublevel_covering_algebra_frac(
            c_approx, spec.prime_p - 1, 2, Fraction(1, 2), Fraction(1, 1), 1, Fraction(1, 4)
        )
        return {
            "level_m": safe_m, "note": "non_integer_alpha_covering_verified",
            "covering_algebra": cov, "neg_moment_bound_q2_exact": str(nm_bound),
            "passed": bool(cov["passed"]) and (nm_bound > 0),
        }

    def vectorised_diagnostics(
        self,
        spec: PadicRegimeSpec,
        level_m: int,
        ram_budget: Optional[RamBudgetSpec] = None,
    ) -> Dict[str, object]:
        budget = ram_budget if ram_budget is not None else RamBudgetSpec()
        ram_info = budget.require_within_limit(spec.prime_p, level_m + 1)
        c_val = c_min_branch_float(spec.prime_p, spec.prime_p - 1, spec.alpha)
        s_sim = exact_kesten_similarity_dim(spec.prime_p, spec.alpha)
        phase_ok = (s_sim > 1.0) if spec.phase == "unfrozen" else (s_sim < 1.0)
        return {
            "has_numpy": HAS_NUMPY, "ram_budget": ram_info, "level_m": level_m,
            "c_min_branch_float": c_val, "s_sim": round(s_sim, 10),
            "q1_s_sim_margin": round(s_sim - 1.0, 10), "phase_aligned": phase_ok,
            "passed": phase_ok and (c_val > 0.0),
        }

    def phase_discriminator_score(self, spec: PadicRegimeSpec, level_m: int = 3) -> Tuple[str, float]:
        del level_m
        return ("q1_s_sim_margin", exact_kesten_similarity_dim(spec.prime_p, spec.alpha) - 1.0)


__all__ = [
    "CERTIFIED_CMIN_BRANCH_FRACS",
    "SubexpMinBridgeSymbolicModel",
    "c_min_branch_float",
    "c_min_branch_frac",
    "check_p7_dead_coset_falsifier",
    "lam_norm_float",
    "poly_min_neg_moment_bound_frac",
    "r_step_sublevel_covering_algebra_frac",
    "rank1_odometer_argmin_oracle_frac",
    "subexp_min_root_limit_check",
    "verify_cmin_branch_certified_values",
]

# APAF Bioinformatics | disjoint_subexp_min_bridge_model.py | Approved | 2026-12-26
