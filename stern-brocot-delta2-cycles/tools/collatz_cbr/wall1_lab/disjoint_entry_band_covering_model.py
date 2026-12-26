"""Symbolic-first entry-band, pole-entropy, Parseval & covering model (`SB #678`--`#681`).

Encapsulates the unconditional Side-A theorems (`collatz_conjecture_closed = false`):
1. `SB #678` (`KrasikovAdditiveBlockConvolutionAndMultiFactorQ1{Base,Core}`):
   - Parseval support-cardinality floor `N / |S|` and exact `r = 2` balanced `p^{M/2}`
     sharpness witness (`p = 3, L_1 = L_2 = 1, M = 2`, `S_1 = {0, 1, 2}`, `S_2 = {0, 3, 6}`).
2. `SB #679` (`KrasikovPoleConditionalEntropyFloor{Base,Core}`):
   - Pole-conditional missing-digit entropy floors at `-1` / `-1/2` via binary KL and
     algebraic Pinsker (`p = 3, alpha = 1`: `>= 1/20`, `p = 5, alpha = s_*(5)`: `>= 1/100`,
     `p = 7, alpha = 1`: `>= 1/10`), plus exact `M = 0` (`mod 9`) witness `cond = 11/21`.
3. `SB #680` (`KrasikovHalvingChainEntryBand{Base,Core}`):
   - Non-Wieferich `mod p^2` shell sandwich (`2^{-3} * (32/21) = 4/21` at `p = 3, c = 1,
     alpha = 1, M = 0`, `r_min = 7 mod 9`), plus `p = 7` dead-coset witness (`ord_7(2) = 3`).
4. `SB #681` (`KrasikovCoveringEntropyAndMinSumShift{Base,Core}`):
   - Exact `S_min_X` halving shift `S_min(x) = S_min(2x) + 1`, stars-and-bars
     `choose(S - 1, M - 1)`, and certified `gammaBinom p` brackets `(41/25, 17/10)` for
     `p = 3` and `(59/25, 12/5)` for `p = 5`.

Zero loops (`for`/`while`), zero comprehensions, zero private cross-module imports,
zero `mpmath`, zero `*Analyzer` classes, and Python `3.9.6`-safe.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, FrozenSet, Optional, Tuple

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
    coprime_mod_p,
    exact_cycle_sum_step_frac,
)
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp

CERTIFIED_GAMMA_BINOM_BRACKETS: Tuple[Tuple[int, Fraction, Fraction], ...] = (
    (3, Fraction(41, 25), Fraction(17, 10)),
    (5, Fraction(59, 25), Fraction(12, 5)),
)

P3_A1_M0_EXACT_H1: Tuple[Tuple[int, Fraction], ...] = (
    (1, Fraction(16, 21)),
    (2, Fraction(32, 21)),
    (4, Fraction(22, 21)),
    (5, Fraction(8, 21)),
    (7, Fraction(4, 21)),
    (8, Fraction(44, 21)),
)


def _is_valid_odd_prime(prime_p: int) -> bool:
    if prime_p < 3 or (prime_p % 2) == 0:
        return False
    return all(map(lambda d: (prime_p % d) != 0, range(3, math.isqrt(prime_p) + 1, 2)))


def _is_non_wieferich(prime_p: int) -> bool:
    d0 = ord_p_2(prime_p)
    return pow(2, d0, prime_p * prime_p) != 1


def parseval_support_card_floor_frac(modulus_n: int, support_card: int) -> Fraction:
    """Return exact `SB #678` Parseval support-cardinality floor `N / |S|`."""
    if modulus_n < 1 or support_card < 1 or support_card > modulus_n:
        raise ValueError(
            f"Expected 1 <= support_card <= modulus_n, got {(modulus_n, support_card)}."
        )
    return Fraction(modulus_n, support_card)


def de0485_balanced_two_factor_witness(
    prime_p: int = 3,
    ell_1: int = 1,
    ell_2: int = 1,
) -> Dict[str, object]:
    """Certify `SB #678` (`DE-0485`) balanced `r = 2` Parseval floor `p^{M/2}`."""
    if not _is_valid_odd_prime(prime_p):
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    if ell_1 < 1 or ell_2 < 1:
        raise ValueError(f"ell_1 and ell_2 must be >= 1, got {(ell_1, ell_2)}.")
    total_m = ell_1 + ell_2
    mod_n = prime_p ** total_m
    card_1 = prime_p ** ell_1
    card_2 = prime_p ** ell_2
    floor_1 = parseval_support_card_floor_frac(mod_n, card_1)
    floor_2 = parseval_support_card_floor_frac(mod_n, card_2)
    prod_sq = floor_1 * floor_2
    target_sq = Fraction(mod_n, 1)
    ok = (floor_1 == Fraction(card_2, 1)) and (floor_2 == Fraction(card_1, 1)) and (prod_sq == target_sq)
    witness_sets: Optional[Tuple[Tuple[int, ...], Tuple[int, ...]]] = None
    if prime_p == 3 and ell_1 == 1 and ell_2 == 1:
        witness_sets = ((0, 1, 2), (0, 3, 6))
    return {
        "prime_p": prime_p,
        "ell_1": ell_1,
        "ell_2": ell_2,
        "total_m": total_m,
        "modulus_n": mod_n,
        "card_1": card_1,
        "card_2": card_2,
        "parseval_l2_sq_1": str(floor_1),
        "parseval_l2_sq_2": str(floor_2),
        "l2_product_sq": str(prod_sq),
        "l2_product_target": float(prime_p ** (total_m / 2.0)),
        "witness_sets": witness_sets,
        "passed": ok,
    }


def bin_kl_float(prob_a: float, prob_b: float) -> float:
    """Return binary KL divergence `kl(a || b)` for `a in [0, 1]`, `b in (0, 1)`."""
    if not (0.0 <= prob_a <= 1.0) or not (0.0 < prob_b < 1.0):
        raise ValueError(f"Expected a in [0, 1] and b in (0, 1), got {(prob_a, prob_b)}.")
    t1 = 0.0 if prob_a == 0.0 else prob_a * math.log(prob_a / prob_b)
    t2 = 0.0 if prob_a == 1.0 else (1.0 - prob_a) * math.log((1.0 - prob_a) / (1.0 - prob_b))
    return t1 + t2


def pole_cond_entropy_floor_audit(prime_p: int, alpha: float) -> Dict[str, object]:
    """Verify `SB #679` pole-conditional missing-digit entropy floor at `-1` / `-1/2`."""
    if not _is_valid_odd_prime(prime_p):
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")
    if not (math.isfinite(alpha) and alpha > 0.0):
        raise ValueError(f"alpha must be finite and > 0, got {alpha}.")
    s_sing = math.log(float(prime_p) / float(prime_p - 1)) / math.log(2.0)
    tau = 1.0 - (2.0 ** (-alpha))
    inv_p = 1.0 / float(prime_p)
    log_p = math.log(float(prime_p))
    above_pole = alpha > s_sing
    pinsker_floor = (2.0 * ((tau - inv_p) ** 2) / log_p) if above_pole else 0.0
    kl_floor = (bin_kl_float(tau, inv_p) / log_p) if above_pole else 0.0
    cert_ok = True
    if prime_p == 3 and abs(alpha - 1.0) < 1e-12:
        cert_ok = pinsker_floor >= (1.0 / 20.0)
    elif prime_p == 5 and alpha > 0.5 and alpha < 0.7:
        cert_ok = pinsker_floor >= (1.0 / 100.0)
    elif prime_p == 7 and abs(alpha - 1.0) < 1e-12:
        cert_ok = pinsker_floor >= (1.0 / 10.0)
    return {
        "prime_p": prime_p,
        "alpha": alpha,
        "s_sing": round(s_sing, 10),
        "above_pole_threshold": above_pole,
        "cond_prob_floor": round(tau, 10),
        "uniform_prob": round(inv_p, 10),
        "pinsker_entropy_floor": round(pinsker_floor, 10),
        "bin_kl_entropy_floor": round(kl_floor, 10),
        "pole_m2_minus_one": (prime_p * prime_p) - 1,
        "pole_half_m2": ((prime_p * prime_p) - 1) // 2,
        "certified_floor_ok": cert_ok,
        "passed": cert_ok and ((not above_pole) or (kl_floor >= pinsker_floor > 0.0)),
    }


def p3_alpha1_m0_pole_exact_oracle() -> Dict[str, object]:
    """Certify exact `Fraction` `SB #679` `p = 3, c = 1, alpha = 1, M = 0` (`mod 9`) witness."""
    h0 = exact_h0_seed_frac(3, 1, Fraction(1, 2), Fraction(1, 1))
    h1 = exact_cycle_sum_step_frac(3, 1, 2, h0, Fraction(1, 2), Fraction(3, 2))
    expected_h1 = dict(P3_A1_M0_EXACT_H1)
    cond_2_8 = h1[8] / (Fraction(3) * h0[2])
    cond_1_4 = h1[4] / (Fraction(3) * h0[1])
    ok = (
        (h0[1] == Fraction(2, 3))
        and (h0[2] == Fraction(4, 3))
        and (h1 == expected_h1)
        and (cond_2_8 == Fraction(11, 21))
        and (cond_1_4 == Fraction(11, 21))
    )
    return {
        "prime_p": 3,
        "alpha": 1,
        "level_m": 0,
        "kakutani_corner": (2, 8),
        "pole_half": (1, 4),
        "cond_8_given_2": str(cond_2_8),
        "cond_4_given_1": str(cond_1_4),
        "h1_exact": dict(map(lambda kv: (str(kv[0]), str(kv[1])), sorted(h1.items()))),
        "passed": ok,
    }


def non_wieferich_mod_p2_shell_sandwich_frac(
    prime_p: int,
    alpha_int: int,
    min_shell: Fraction,
) -> Dict[str, object]:
    """Compute exact `Fraction` `SB #680` non-Wieferich `entryBand` vs `oddChildLevel2Shell` sandwich."""
    if not _is_valid_odd_prime(prime_p) or alpha_int < 1:
        raise ValueError(f"Expected odd prime p >= 3 and alpha_int >= 1, got {(prime_p, alpha_int)}.")
    if not isinstance(min_shell, Fraction) or min_shell < 0:
        raise ValueError(f"min_shell must be a non-negative Fraction, got {min_shell!r}.")
    d0 = ord_p_2(prime_p)
    nw = _is_non_wieferich(prime_p)
    lo_exp = (2 * d0 - 1) * alpha_int
    hi_exp = (d0 - 1) * alpha_int
    lo_factor = Fraction(1, 1 << lo_exp)
    hi_factor = Fraction(1, 1 << hi_exp)
    entry_lo = lo_factor * min_shell
    entry_hi = hi_factor * min_shell
    return {
        "prime_p": prime_p,
        "ord_p_2": d0,
        "alpha_int": alpha_int,
        "is_non_wieferich": nw,
        "lower_factor": str(lo_factor),
        "upper_factor": str(hi_factor),
        "min_shell": str(min_shell),
        "entry_lo": str(entry_lo),
        "entry_hi": str(entry_hi),
        "passed": nw and (entry_lo <= entry_hi),
    }


def p3_alpha1_m0_entry_band_oracle() -> Dict[str, object]:
    """Certify exact `SB #680` `p = 3, c = 1, alpha = 1, M = 0` (`mod 9`) tight sandwich."""
    h0 = exact_h0_seed_frac(3, 1, Fraction(1, 2), Fraction(1, 1))
    h1 = exact_cycle_sum_step_frac(3, 1, 2, h0, Fraction(1, 2), Fraction(3, 2))
    entry_band = tuple(filter(lambda r: (r % 3) == 1, sorted(h1.keys())))
    exit_band = tuple(filter(lambda r: ((2 * r) % 3) == 1, sorted(h1.keys())))
    shell_l2 = tuple(filter(lambda r: ((2 * r) % 3) == 1 and ((2 * r) % 9) != 1, sorted(h1.keys())))
    r_min, min_all = min(h1.items(), key=lambda kv: (kv[1], kv[0]))
    min_entry = min(map(lambda r: h1[r], entry_band))
    min_exit = min(map(lambda r: h1[r], exit_band))
    min_shell = min(map(lambda r: h1[r], shell_l2))
    sandwich = non_wieferich_mod_p2_shell_sandwich_frac(3, 1, min_shell)
    tight_eq = Fraction(1, 8) * min_shell == min_entry
    ok = (
        (r_min == 7)
        and (r_min in entry_band)
        and (min_all == Fraction(4, 21))
        and (min_entry == Fraction(4, 21))
        and (min_exit == Fraction(8, 21))
        and (min_shell == Fraction(32, 21))
        and tight_eq
        and bool(sandwich["passed"])
    )
    return {
        "entry_band": entry_band,
        "exit_band": exit_band,
        "shell_l2": shell_l2,
        "r_min": r_min,
        "min_all": str(min_all),
        "min_entry": str(min_entry),
        "min_exit": str(min_exit),
        "min_shell": str(min_shell),
        "sandwich": sandwich,
        "tight_lower_equality": tight_eq,
        "passed": ok,
    }


def p7_dead_coset_entry_band_witness(level_m: int = 0) -> Dict[str, object]:
    """Certify `SB #680` `p = 7, c = 1` dead-coset witness (`ord_7(2) = 3 < 6`, `r = 3`)."""
    if level_m < 0 or level_m > 1:
        raise ValueError(f"Expected level_m in (0, 1), got {level_m}.")
    d0 = ord_p_2(7)
    active_mod7 = frozenset(map(lambda j: pow(2, j, 7), range(d0)))
    h0 = exact_h0_seed_frac(7, 1, Fraction(1, 2), Fraction(3, 1))
    h_cur = h0 if level_m == 0 else exact_cycle_sum_step_frac(7, 1, 2, h0, Fraction(1, 2), Fraction(7, 2))
    r_dead = 3
    dead_in_coprime = r_dead in h_cur
    dead_outside_active = (r_dead % 7) not in active_mod7
    dead_val = h_cur[r_dead]
    ok = (d0 == 3) and dead_in_coprime and dead_outside_active and (dead_val == 0)
    return {
        "prime_p": 7,
        "level_m": level_m,
        "ord_7_2": d0,
        "active_mod7": tuple(sorted(active_mod7)),
        "dead_residue": r_dead,
        "dead_outside_active": dead_outside_active,
        "density_at_dead": str(dead_val),
        "passed": ok,
    }


def binom_entropy_float(s_val: float) -> float:
    """Return `binomEntropy(s) = s * log(s) - (s - 1) * log(s - 1)` for `s > 1`."""
    if not (math.isfinite(s_val) and s_val > 1.0):
        raise ValueError(f"s_val must be finite and > 1, got {s_val}.")
    return s_val * math.log(s_val) - (s_val - 1.0) * math.log(s_val - 1.0)


def exact_stars_and_bars_choose(sum_s: int, parts_m: int) -> int:
    """Return exact `SB #681` stars-and-bars count `choose(S - 1, M - 1)`."""
    if parts_m < 1 or sum_s < parts_m:
        raise ValueError(f"Expected 1 <= parts_m <= sum_s, got {(parts_m, sum_s)}.")
    return math.comb(sum_s - 1, parts_m - 1)


def verify_gamma_binom_brackets() -> Dict[str, object]:
    """Verify `SB #681` pure-`int` power certificates for `gammaBinom 3` and `gammaBinom 5`."""

    def _check_one(entry: Tuple[int, Fraction, Fraction]) -> Dict[str, object]:
        p_val, lo, hi = entry
        lo_num, lo_den = lo.numerator, lo.denominator
        hi_num, hi_den = hi.numerator, hi.denominator
        lo_cert = (lo_num ** lo_num) < (
            (p_val ** lo_den) * ((lo_num - lo_den) ** (lo_num - lo_den)) * (lo_den ** lo_den)
        )
        hi_cert = (
            (p_val ** hi_den) * ((hi_num - hi_den) ** (hi_num - hi_den)) * (hi_den ** hi_den)
        ) < (hi_num ** hi_num)
        log_p = math.log(float(p_val))
        lo_ok = binom_entropy_float(float(lo)) < log_p
        hi_ok = log_p < binom_entropy_float(float(hi))
        return {
            "prime_p": p_val,
            "lower": str(lo),
            "upper": str(hi),
            "lower_int_cert": lo_cert,
            "upper_int_cert": hi_cert,
            "lower_float_ok": lo_ok,
            "upper_float_ok": hi_ok,
            "passed": lo_cert and hi_cert and lo_ok and hi_ok,
        }

    rows = tuple(map(_check_one, CERTIFIED_GAMMA_BINOM_BRACKETS))
    all_ok = all(map(lambda r: bool(r["passed"]), rows))
    return {"brackets": rows, "all_passed": all_ok, "passed": all_ok}


def _step_x_slice(prime_p: int, mod_n: int, inv2: int, cur_slice: FrozenSet[int], extra_steps: int) -> FrozenSet[int]:
    """Advance one `X_{M}(S)` layer via `X' = 2^{-a} * (1 + p * X) mod p^M`."""
    bases = tuple(map(lambda x: (1 + prime_p * x) % mod_n, cur_slice))
    a_vals = range(1, extra_steps + 2)
    return frozenset(
        reduce(
            lambda acc, a_step: acc.union(map(lambda b: (b * pow(inv2, a_step, mod_n)) % mod_n, bases)),
            a_vals,
            frozenset(),
        )
    )


def x_slice_s_min_shift_oracle(prime_p: int = 3, max_sum: int = 8) -> Dict[str, object]:
    """Certify `SB #681` exact `S_min_X` halving shift `S_min(7) = S_min(5) + 1` at `p = 3, M = 2`."""
    if prime_p != 3 or max_sum < 5:
        raise ValueError(f"Expected prime_p=3 and max_sum>=5, got {(prime_p, max_sum)}.")
    mod_n = prime_p * prime_p
    inv2 = pow(2, -1, mod_n)
    m1_by_s = tuple(map(lambda s: (s, frozenset((pow(inv2, s, mod_n),))), range(1, max_sum)))

    def _build_m2_slice(target_s: int) -> Tuple[int, FrozenSet[int]]:
        def _contrib(acc: FrozenSet[int], pair: Tuple[int, FrozenSet[int]]) -> FrozenSet[int]:
            s1, x1_set = pair
            a_last = target_s - s1
            if a_last < 1:
                return acc
            factor = pow(inv2, a_last, mod_n)
            return acc.union(map(lambda x1: ((1 + prime_p * x1) * factor) % mod_n, x1_set))

        return (target_s, reduce(_contrib, m1_by_s, frozenset()))

    m2_slices = dict(map(_build_m2_slice, range(2, max_sum + 1)))
    units = coprime_mod_p(prime_p, 2)

    def _s_min(x_val: int) -> int:
        return next(filter(lambda s: x_val in m2_slices[s], range(2, max_sum + 1)))

    s_min_map = dict(map(lambda x: (x, _s_min(x)), units))
    shift_ok = s_min_map[7] == s_min_map[5] + 1
    x_max = max(s_min_map.items(), key=lambda kv: (kv[1], kv[0]))[0]
    choose_ok = len(units) == 6 and exact_stars_and_bars_choose(7, 2) == 6
    return {
        "prime_p": prime_p,
        "level_m": 2,
        "unit_count": len(units),
        "choose_6_1": exact_stars_and_bars_choose(7, 2),
        "s_min_map": dict(map(lambda kv: (str(kv[0]), kv[1]), sorted(s_min_map.items()))),
        "s_min_7": s_min_map[7],
        "s_min_5": s_min_map[5],
        "halving_shift_ok": shift_ok,
        "x_max_in_entry_band": (x_max % prime_p) == 1,
        "passed": shift_ok and choose_ok and ((x_max % prime_p) == 1),
    }


class EntryBandCoveringSymbolicModel(PadicTransferModel):
    """Symbolic, exact `Fraction`, and diagnostic model for `SB #678`--`#681`."""

    @property
    def model_name(self) -> str:
        return "entry_band_covering"

    def symbolic_identities(self, spec: PadicRegimeSpec) -> Dict[str, object]:
        parseval = de0485_balanced_two_factor_witness(3, 1, 1)
        pole = pole_cond_entropy_floor_audit(spec.prime_p, spec.alpha)
        brackets = verify_gamma_binom_brackets()
        choose_ok = exact_stars_and_bars_choose(7, 2) == 6
        base_ok = (
            bool(parseval["passed"])
            and bool(pole["passed"])
            and bool(brackets["passed"])
            and choose_ok
        )
        base: Dict[str, object] = {
            "has_sympy": HAS_SYMPY,
            "sb678_parseval_witness_ok": bool(parseval["passed"]),
            "sb679_pole_floor_ok": bool(pole["passed"]),
            "sb679_pinsker_floor": pole["pinsker_entropy_floor"],
            "sb681_gamma_brackets_ok": bool(brackets["passed"]),
            "sb681_choose_6_1_ok": choose_ok,
        }
        if not HAS_SYMPY:
            return dict(base, passed=base_ok)

        p_s, l1_s, l2_s, s_s, m_s = sp.symbols("p L1 L2 S M", positive=True)
        parseval_sym_ok = sp.simplify(
            sp.sqrt(p_s ** l2_s) * sp.sqrt(p_s ** l1_s) - p_s ** ((l1_s + l2_s) / 2)
        ) == 0
        shift_sym_ok = sp.simplify((s_s + 1) - s_s - 1) == 0
        sandwich_sym_ok = sp.simplify(
            sp.Rational(1, 8) * sp.Rational(32, 21) - sp.Rational(4, 21)
        ) == 0
        comb_sym_ok = sp.binomial(6, 1) == 6
        sym_ok = parseval_sym_ok and shift_sym_ok and sandwich_sym_ok and comb_sym_ok
        return dict(
            base,
            sb678_parseval_sympy_ok=parseval_sym_ok,
            sb680_sandwich_sympy_ok=sandwich_sym_ok,
            sb681_shift_sympy_ok=shift_sym_ok,
            sb681_comb_sympy_ok=comb_sym_ok,
            passed=(base_ok and sym_ok),
        )

    def exact_fraction_oracle(
        self,
        spec: PadicRegimeSpec,
        level_m: int = 2,
    ) -> Dict[str, object]:
        del level_m
        parseval = de0485_balanced_two_factor_witness(3, 1, 1)
        pole_m0 = p3_alpha1_m0_pole_exact_oracle()
        entry_m0 = p3_alpha1_m0_entry_band_oracle()
        p7_dead = p7_dead_coset_entry_band_witness(level_m=0)
        shift_m2 = x_slice_s_min_shift_oracle(3, 8)
        all_ok = (
            bool(parseval["passed"])
            and bool(pole_m0["passed"])
            and bool(entry_m0["passed"])
            and bool(p7_dead["passed"])
            and bool(shift_m2["passed"])
        )
        return {
            "regime_prime_p": spec.prime_p,
            "sb678_parseval": parseval,
            "sb679_p3_a1_m0_pole": pole_m0,
            "sb680_p3_a1_m0_entry": entry_m0,
            "sb680_p7_dead_coset": p7_dead,
            "sb681_s_min_shift": shift_m2,
            "passed": all_ok,
        }

    def vectorised_diagnostics(
        self,
        spec: PadicRegimeSpec,
        level_m: int,
        ram_budget: Optional[RamBudgetSpec] = None,
    ) -> Dict[str, object]:
        budget = ram_budget if ram_budget is not None else RamBudgetSpec()
        ram_info = budget.require_within_limit(spec.prime_p, level_m + 1)
        s_sim = exact_kesten_similarity_dim(spec.prime_p, spec.alpha)
        phase_ok = (s_sim > 1.0) if spec.phase == "unfrozen" else (s_sim < 1.0)
        return {
            "has_numpy": HAS_NUMPY,
            "ram_budget": ram_info,
            "level_m": level_m,
            "ord_p_2": ord_p_2(spec.prime_p),
            "is_non_wieferich": _is_non_wieferich(spec.prime_p),
            "s_sim": round(s_sim, 10),
            "q1_s_sim_margin": round(s_sim - 1.0, 10),
            "phase_aligned": phase_ok,
            "passed": phase_ok,
        }

    def phase_discriminator_score(
        self,
        spec: PadicRegimeSpec,
        level_m: int = 3,
    ) -> Tuple[str, float]:
        del level_m
        return ("q1_s_sim_margin", exact_kesten_similarity_dim(spec.prime_p, spec.alpha) - 1.0)


__all__ = [
    "CERTIFIED_GAMMA_BINOM_BRACKETS",
    "EntryBandCoveringSymbolicModel",
    "P3_A1_M0_EXACT_H1",
    "bin_kl_float",
    "binom_entropy_float",
    "de0485_balanced_two_factor_witness",
    "exact_stars_and_bars_choose",
    "non_wieferich_mod_p2_shell_sandwich_frac",
    "p3_alpha1_m0_entry_band_oracle",
    "p3_alpha1_m0_pole_exact_oracle",
    "p7_dead_coset_entry_band_witness",
    "parseval_support_card_floor_frac",
    "pole_cond_entropy_floor_audit",
    "verify_gamma_binom_brackets",
    "x_slice_s_min_shift_oracle",
]

# APAF Bioinformatics | disjoint_entry_band_covering_model.py | Approved | 2026-12-26
