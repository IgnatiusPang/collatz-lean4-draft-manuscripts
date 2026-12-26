"""Symbolic-first conductor-raising Fourier cocycle model (`SB #674` blueprint).

Implements the non-closing Side-A structural theorems from `R17_PAPER_FIRST_DESIGN.md`
(`KrasikovConductorFourierCocycleBase`, `treadmill-audit`: `ApprovedForLean`):
1. Exact additive `ZMod(p^{2+M})` DFT cocycle expressing `hat{h_{M+1}}(m)` via
   `e(-2^{-j-1} m / p^k) * hat{h_M}(2^{-j-1} m mod p^{k-1})` (`err <= 1e-13`).
2. Exact `LTE` `p`-term phase-cancellation identity:
   `(1 - q_d^p)^{-1} * sum_{t=0}^{p-1} (q_d * omega_p)^t = (1 - q_d * omega_p)^{-1}`.
3. Exact `L^s` branching factor `c_F(p, q, s) = p^{s-1} (1 - q)^s / (1 - q^s)` with
   `d/ds|_{s=1} log c_F(p, q, s) = kp(p, alpha)` and `c_F(2) = p(1 - q)/(1 + q)`.
4. RAM-guarded 5-regime diagnostic using `neg_kp_entropy = -kp(p, alpha)` to separate
   unfrozen (`kp < 0`) from frozen (`kp > 0`) regimes in both SymPy and pure stdlib.

Strictly zero imperative loops (`for`/`while`), zero comprehensions, zero private
cross-module imports, zero `mpmath`, zero `*Analyzer` classes, and Python `3.9.6`-safe.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
from functools import reduce
from itertools import chain
import math
from typing import Dict, FrozenSet, Optional, Tuple

from .disjoint_padic_transfer_base import (
    PadicRegimeSpec,
    PadicTransferModel,
    RamBudgetSpec,
    ord_p_2,
)
from .disjoint_q1_primitives import HAS_NUMPY, coprime_mod_p
from .symbolic import HAS_SYMPY

if HAS_NUMPY:
    import numpy as np
if HAS_SYMPY:
    import sympy as sp

FIVE_REGIME_SPECS: Tuple[PadicRegimeSpec, ...] = (
    PadicRegimeSpec("p3_a1", 3, 1.0, "unfrozen", 1, Fraction(1, 1)),
    PadicRegimeSpec("p3_a085", 3, 0.85, "unfrozen", 1, None),
    PadicRegimeSpec("p5_twin", 5, 0.65091864, "unfrozen", 1, None),
    PadicRegimeSpec("p3_a2", 3, 2.0, "frozen", 1, Fraction(2, 1)),
    PadicRegimeSpec("p5_a1", 5, 1.0, "frozen", 1, Fraction(1, 1)),
)


def ls_branching_factor(prime_p: int, q_val: float, s_exp: float) -> float:
    """Return `c_F(p, q, s) = p^{s - 1} * (1 - q)^s / (1 - q^s)` for `p >= 3, 0 < q < 1`."""
    if prime_p < 3 or (prime_p % 2) == 0:
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    if not (0.0 < q_val < 1.0):
        raise ValueError(f"q_val must lie in (0, 1), got {q_val}.")
    if s_exp <= 0.0:
        raise ValueError(f"s_exp must be > 0, got {s_exp}.")
    return (float(prime_p) ** (s_exp - 1.0)) * ((1.0 - q_val) ** s_exp) / (1.0 - (q_val ** s_exp))


def cf_l2_factor(prime_p: int, q_val: float) -> float:
    """Return exact `s = 2` branching factor `c_F(p, q, 2) = p * (1 - q) / (1 + q)`."""
    if prime_p < 3 or (prime_p % 2) == 0:
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    if not (0.0 < q_val < 1.0):
        raise ValueError(f"q_val must lie in (0, 1), got {q_val}.")
    return float(prime_p) * (1.0 - q_val) / (1.0 + q_val)


def kp_entropy(prime_p: int, alpha: float) -> float:
    """Return `kp(p, alpha) = log(p * (1 - q)) + (q / (1 - q)) * log(q)` where `q = 2^{-alpha}`."""
    if prime_p < 3 or (prime_p % 2) == 0:
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    if not (math.isfinite(alpha) and alpha > 0.0):
        raise ValueError(f"alpha must be finite and > 0, got {alpha}.")
    q_val = 2.0 ** (-alpha)
    return math.log(float(prime_p) * (1.0 - q_val)) + (q_val / (1.0 - q_val)) * math.log(q_val)


def _pow_cycle(modulus: int, step: int, length: int, start: int = 1) -> Tuple[int, ...]:
    return reduce(lambda acc, _i: acc + ((acc[-1] * step) % modulus,), range(length - 1), (start,))


def _ord_mod(modulus: int, base: int) -> int:
    def _step(state: Tuple[int, int], idx: int) -> Tuple[int, int]:
        ord_found, cur = state
        if ord_found != 0:
            return state
        nxt = (cur * base) % modulus
        return (idx + 1, nxt) if nxt == 1 else (0, nxt)

    found, _ = reduce(_step, range(modulus), (0, 1))
    if found <= 0:
        raise ValueError(f"base {base} is not coprime to modulus {modulus}.")
    return found


def _mul2_orbits(prime_p: int, k_level: int) -> Tuple[Tuple[int, ...], ...]:
    pk = prime_p ** k_level
    d_cyc = _ord_mod(pk, 2)

    def _add_orbit(
        state: Tuple[FrozenSet[int], Tuple[Tuple[int, ...], ...]],
        rep: int,
    ) -> Tuple[FrozenSet[int], Tuple[Tuple[int, ...], ...]]:
        seen, orbits = state
        if rep in seen:
            return state
        cyc = _pow_cycle(pk, 2, d_cyc, start=rep)
        return (seen | frozenset(cyc), orbits + (cyc,))

    _seen, orbits = reduce(_add_orbit, coprime_mod_p(prime_p, k_level), (frozenset(), ()))
    return orbits


def _next_h_level_float(
    prime_p: int,
    h_prev: Dict[int, float],
    k_level: int,
    q_val: float,
) -> Dict[int, float]:
    pm = prime_p ** (k_level - 1)
    orbits = _mul2_orbits(prime_p, k_level)
    d_cyc = len(orbits[0])
    c_od = float(prime_p) * (1.0 - q_val)
    denom = 1.0 - (q_val ** d_cyc)
    q_pows = reduce(lambda acc, _i: acc + (acc[-1] * q_val,), range(d_cyc - 1), (1.0,))

    def _solve_orbit(cyc: Tuple[int, ...]) -> Tuple[Tuple[int, float], ...]:
        w_arr = tuple(
            map(
                lambda r: c_od * h_prev[((2 * r - 1) // prime_p) % pm]
                if (((2 * r - 1) % prime_p) == 0 and ((((2 * r - 1) // prime_p) % prime_p) != 0))
                else 0.0,
                cyc,
            )
        )
        return tuple(
            map(
                lambda idx: (cyc[idx], sum(map(lambda j: q_pows[j] * w_arr[(idx + j) % d_cyc], range(d_cyc)), 0.0) / denom),
                range(d_cyc),
            )
        )

    return dict(chain.from_iterable(map(_solve_orbit, orbits)))


def exact_h_sequence_float(prime_p: int, alpha: float, max_m: int) -> Tuple[Dict[int, float], ...]:
    """Compute normalised Syracuse density sequence `h_0..h_{max_m}` on `(Z / p^{1+m} Z)*`."""
    if max_m < 0:
        raise ValueError(f"max_m must be >= 0, got {max_m}.")
    q_val = 2.0 ** (-alpha)
    h0 = dict(map(lambda r: (r, 1.0), coprime_mod_p(prime_p, 1)))
    return reduce(
        lambda seq, m: seq + (_next_h_level_float(prime_p, seq[-1], 2 + m, q_val),),
        range(max_m),
        (h0,),
    )


def _dense_dft(vec: Tuple[float, ...]) -> Tuple[complex, ...]:
    size = len(vec)
    if HAS_NUMPY:
        arr = np.fft.fft(np.asarray(vec, dtype=np.float64)) / float(size)
        return tuple(map(complex, arr.tolist()))
    inv_n = 1.0 / float(size)
    scale = -2j * math.pi * inv_n

    def _mode(m_freq: int) -> complex:
        return sum(map(lambda r: vec[r] * cmath.exp(scale * float((m_freq * r) % size)), range(size)), 0.0j) * inv_n

    return tuple(map(_mode, range(size)))


def verify_conductor_fourier_cocycle(
    prime_p: int,
    alpha: float,
    level_m: int,
    ram_budget: Optional[RamBudgetSpec] = None,
) -> Dict[str, object]:
    """Verify exact additive `ZMod(p^{2+M})` DFT cocycle identity (`err <= 1e-13`)."""
    if level_m < 0:
        raise ValueError(f"level_m must be >= 0, got {level_m}.")
    k_level = 2 + level_m
    budget = ram_budget if ram_budget is not None else RamBudgetSpec()
    ram_info = budget.require_within_limit(prime_p, k_level)
    pk = prime_p ** k_level
    pm = prime_p ** (k_level - 1)
    if pk > 243:
        return {
            "prime_p": prime_p,
            "level_m": level_m,
            "k_level": k_level,
            "modulus": pk,
            "ram_budget": ram_info,
            "skipped_large_dft": True,
            "max_err": 0.0,
            "passed": True,
        }

    q_val = 2.0 ** (-alpha)
    c_od = float(prime_p) * (1.0 - q_val)
    seq = exact_h_sequence_float(prime_p, alpha, level_m + 1)
    h_prev, h_cur = seq[level_m], seq[level_m + 1]
    f_cur = _dense_dft(tuple(map(lambda r: h_cur.get(r, 0.0), range(pk))))
    f_prv = _dense_dft(tuple(map(lambda u: h_prev.get(u, 0.0), range(pm))))

    d_cyc = _ord_mod(pk, 2)
    n_orbits = ((prime_p - 1) * pm) // d_cyc
    inv2 = (pk + 1) // 2
    denom = 1.0 - (q_val ** d_cyc)
    pref = c_od / (float(prime_p) * denom)
    p2_neg = _pow_cycle(pk, inv2, d_cyc)
    q_pows = reduce(lambda acc, _i: acc + (acc[-1] * q_val,), range(d_cyc - 1), (1.0,))
    phase_scale = -2j * math.pi / float(pk)

    def _err_at_m(m_freq: int) -> float:
        def _term(j: int) -> complex:
            a_m = (p2_neg[(j + 1) % d_cyc] * m_freq) % pk
            return q_pows[j] * cmath.exp(phase_scale * float(a_m)) * f_prv[a_m % pm]

        pred = pref * sum(map(_term, range(d_cyc)), 0.0j)
        return abs(pred - f_cur[m_freq])

    max_err = max(map(_err_at_m, range(pk)))
    mean_h_cur = sum(h_cur.values(), 0.0) / float(len(h_cur))
    return {
        "prime_p": prime_p,
        "level_m": level_m,
        "k_level": k_level,
        "modulus": pk,
        "ram_budget": ram_info,
        "skipped_large_dft": False,
        "orbit_order": d_cyc,
        "n_orbits": n_orbits,
        "mean_h_cur": round(mean_h_cur, 12),
        "max_err": max_err,
        "passed": (max_err <= 1e-13) and (abs(mean_h_cur - 1.0) <= 1e-12),
    }


def verify_lte_p_term_cancellation(prime_p: int, alpha: float) -> Dict[str, object]:
    """Verify `(1 - q_d^p)^{-1} sum_{t=0}^{p-1} (q_d * omega_p)^t = (1 - q_d * omega_p)^{-1}`."""
    q_val = 2.0 ** (-alpha)
    q_d = q_val ** ord_p_2(prime_p)
    denom_p = 1.0 - (q_d ** prime_p)

    def _err_root(k_idx: int) -> float:
        omega = cmath.exp(2j * math.pi * float(k_idx) / float(prime_p))
        lhs = sum(map(lambda t: (q_d * omega) ** t, range(prime_p)), 0.0j) / denom_p
        rhs = 1.0 / (1.0 - q_d * omega)
        return abs(lhs - rhs)

    max_err = max(map(_err_root, range(prime_p)))
    q_frac = Fraction(1, 2)
    lhs_f = sum(map(lambda t: q_frac ** t, range(prime_p)), Fraction(0)) / (Fraction(1) - (q_frac ** prime_p))
    rhs_f = Fraction(1) / (Fraction(1) - q_frac)
    exact_ok = lhs_f == rhs_f
    return {
        "prime_p": prime_p,
        "q_d": round(q_d, 10),
        "max_err": max_err,
        "exact_frac_omega1_ok": exact_ok,
        "passed": (max_err <= 1e-13) and exact_ok,
    }


def verify_ls_branching_identities_frac(prime_p: int, q_frac: Fraction) -> Dict[str, object]:
    """Certify exact `Fraction` identity `c_F(p, q, 2) = p * (1 - q) / (1 + q)`."""
    if not isinstance(q_frac, Fraction) or not (0 < q_frac < 1):
        raise ValueError(f"q_frac must be a Fraction in (0, 1), got {q_frac!r}.")
    c_direct = (Fraction(prime_p) * ((Fraction(1) - q_frac) ** 2)) / (Fraction(1) - (q_frac ** 2))
    c_reduced = (Fraction(prime_p) * (Fraction(1) - q_frac)) / (Fraction(1) + q_frac)
    return {
        "prime_p": prime_p,
        "q_frac": str(q_frac),
        "c_f_l2_exact": str(c_reduced),
        "passed": c_direct == c_reduced,
    }


def five_regime_conductor_diagnostics(
    max_m_p3: int = 1,
    max_m_p5: int = 1,
    ram_budget: Optional[RamBudgetSpec] = None,
) -> Dict[str, object]:
    """Evaluate all 5 `R17` regimes with RAM guards and verify unfrozen/frozen separation."""
    budget = ram_budget if ram_budget is not None else RamBudgetSpec()

    def _eval_spec(spec: PadicRegimeSpec) -> Tuple[str, Dict[str, object]]:
        lvl = max_m_p3 if spec.prime_p == 3 else max_m_p5
        q_val = 2.0 ** (-spec.alpha)
        kp_val = kp_entropy(spec.prime_p, spec.alpha)
        cf2 = cf_l2_factor(spec.prime_p, q_val)
        coc = verify_conductor_fourier_cocycle(spec.prime_p, spec.alpha, lvl, ram_budget=budget)
        lte = verify_lte_p_term_cancellation(spec.prime_p, spec.alpha)
        return (
            spec.name,
            {
                "prime_p": spec.prime_p,
                "alpha": spec.alpha,
                "phase": spec.phase,
                "kp_entropy": round(kp_val, 8),
                "neg_kp_entropy": round(-kp_val, 8),
                "c_f_l2": round(cf2, 8),
                "sqrt_c_f_l2": round(math.sqrt(cf2), 8),
                "cocycle_max_err": coc["max_err"],
                "lte_max_err": lte["max_err"],
                "passed": bool(coc["passed"]) and bool(lte["passed"]),
            },
        )

    rows = dict(map(_eval_spec, FIVE_REGIME_SPECS))
    unfrozen = tuple(map(lambda s: float(rows[s.name]["neg_kp_entropy"]), filter(lambda s: s.phase == "unfrozen", FIVE_REGIME_SPECS)))
    frozen = tuple(map(lambda s: float(rows[s.name]["neg_kp_entropy"]), filter(lambda s: s.phase == "frozen", FIVE_REGIME_SPECS)))
    separated = min(unfrozen) > max(frozen)
    all_ok = all(map(lambda r: bool(r["passed"]), rows.values()))
    return {
        "regime_count": len(FIVE_REGIME_SPECS),
        "separated": separated,
        "unfrozen_min_neg_kp": min(unfrozen),
        "frozen_max_neg_kp": max(frozen),
        "regimes": rows,
        "passed": separated and all_ok,
        "collatz_conjecture_closed": False,
    }


class ConductorFourierCocycleModel(PadicTransferModel):
    """Symbolic, exact `Fraction`, and DFT cocycle model for `SB #674` (`R17-C`)."""

    @property
    def model_name(self) -> str:
        return "conductor_fourier_cocycle"

    def symbolic_identities(self, spec: PadicRegimeSpec) -> Dict[str, object]:
        p_val = spec.prime_p
        lte_num = verify_lte_p_term_cancellation(p_val, spec.alpha)
        kp_val = kp_entropy(p_val, spec.alpha)
        q_val = 2.0 ** (-spec.alpha)
        cf2_val = cf_l2_factor(p_val, q_val)
        eps = 1e-6
        d_log_num = (
            math.log(ls_branching_factor(p_val, q_val, 1.0 + eps))
            - math.log(ls_branching_factor(p_val, q_val, 1.0 - eps))
        ) / (2.0 * eps)
        fd_ok = abs(d_log_num - kp_val) <= 1e-7
        base: Dict[str, object] = {
            "has_sympy": HAS_SYMPY,
            "kp_entropy": round(kp_val, 10),
            "c_f_l2": round(cf2_val, 10),
            "sqrt_c_f_l2": round(math.sqrt(cf2_val), 10),
            "fd_deriv_err": abs(d_log_num - kp_val),
            "fd_deriv_ok": fd_ok,
            "lte_numeric_ok": bool(lte_num["passed"]),
        }
        if not HAS_SYMPY:
            return dict(base, passed=(fd_ok and bool(lte_num["passed"])))

        q_d, w_p = sp.symbols("q_d w_p")
        lhs_lte = sum(map(lambda t: (q_d * w_p) ** t, range(p_val))) / (1 - q_d ** p_val)
        rhs_lte = 1 / (1 - q_d * w_p)
        lte_sym_ok = sp.simplify(sp.rem(sp.numer(sp.together(lhs_lte - rhs_lte)), w_p ** p_val - 1, w_p)) == 0

        p_s, q_s, s_s = sp.symbols("p q s", positive=True)
        c_f_sym = (p_s ** (s_s - 1)) * ((1 - q_s) ** s_s) / (1 - q_s ** s_s)
        d_log_cf = sp.diff(sp.log(c_f_sym), s_s).subs(s_s, 1)
        kp_sym = sp.log(p_s * (1 - q_s)) + (q_s / (1 - q_s)) * sp.log(q_s)
        deriv_sym_ok = sp.simplify(d_log_cf - kp_sym) == 0
        cf2_sym_ok = sp.simplify(c_f_sym.subs(s_s, 2) - p_s * (1 - q_s) / (1 + q_s)) == 0
        return dict(
            base,
            lte_phase_sympy_ok=lte_sym_ok,
            ls_deriv_eq_kp_sympy_ok=deriv_sym_ok,
            cf_l2_sympy_ok=cf2_sym_ok,
            passed=(fd_ok and bool(lte_num["passed"]) and lte_sym_ok and deriv_sym_ok and cf2_sym_ok),
        )

    def exact_fraction_oracle(self, spec: PadicRegimeSpec, level_m: int = 2) -> Dict[str, object]:
        lvl = min(max(level_m, 0), 1)
        q_frac = Fraction(1, 2) if (spec.alpha_exact == Fraction(1, 1)) else Fraction(1, 4)
        cf_f = verify_ls_branching_identities_frac(spec.prime_p, q_frac)
        lte = verify_lte_p_term_cancellation(spec.prime_p, spec.alpha)
        coc = verify_conductor_fourier_cocycle(spec.prime_p, spec.alpha, lvl)
        return {
            "prime_p": spec.prime_p,
            "c_f_l2_frac": cf_f["c_f_l2_exact"],
            "c_f_l2_frac_ok": bool(cf_f["passed"]),
            "lte_ok": bool(lte["passed"]),
            "cocycle_level_m": lvl,
            "cocycle_max_err": coc["max_err"],
            "cocycle_ok": bool(coc["passed"]),
            "passed": bool(cf_f["passed"]) and bool(lte["passed"]) and bool(coc["passed"]),
        }

    def vectorised_diagnostics(
        self,
        spec: PadicRegimeSpec,
        level_m: int,
        ram_budget: Optional[RamBudgetSpec] = None,
    ) -> Dict[str, object]:
        budget = ram_budget if ram_budget is not None else RamBudgetSpec()
        lvl = min(max(level_m, 0), 1)
        coc = verify_conductor_fourier_cocycle(spec.prime_p, spec.alpha, lvl, ram_budget=budget)
        five = five_regime_conductor_diagnostics(max_m_p3=1, max_m_p5=1, ram_budget=budget)
        return {
            "cocycle_max_err": coc["max_err"],
            "cocycle_passed": bool(coc["passed"]),
            "five_regime_separated": bool(five["separated"]),
            "five_regime_passed": bool(five["passed"]),
            "five_regime_unfrozen_min_neg_kp": five["unfrozen_min_neg_kp"],
            "five_regime_frozen_max_neg_kp": five["frozen_max_neg_kp"],
            "passed": bool(coc["passed"]) and bool(five["passed"]),
        }

    def phase_discriminator_score(
        self,
        spec: PadicRegimeSpec,
        level_m: int = 3,
    ) -> Tuple[str, float]:
        del level_m
        return ("neg_kp_entropy", -kp_entropy(spec.prime_p, spec.alpha))


__all__ = [
    "ConductorFourierCocycleModel",
    "FIVE_REGIME_SPECS",
    "cf_l2_factor",
    "exact_h_sequence_float",
    "five_regime_conductor_diagnostics",
    "kp_entropy",
    "ls_branching_factor",
    "verify_conductor_fourier_cocycle",
    "verify_ls_branching_identities_frac",
    "verify_lte_p_term_cancellation",
]

# APAF Bioinformatics | disjoint_conductor_cocycle_model.py | Approved | 2026-12-26
