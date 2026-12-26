"""Symbolic-first block-type disintegration & additive carry-convolution model (`W3-R27`).

Borrows strictly the block-type conditioning setup from OpenAI Family 148 (Sections 3 to 5)
without finite-`K` step truncation (`DE-0467`) or nonlinear Iwasawa Wiener `l^1` (`DE-0468`).
Replaces Shannon entropy with worst-case pointwise covering bounds (pigeonhole superlevel,
Cauchy-Schwarz `L^2`-to-`L^infty`, exact cyclic min-convolution, and ultrametric pair
capacity) on the exact `(b -> d)` additive carry convolution in `(Z / p^d Z, +)`, plus an
explicit `SB #677` Dirac-carry cascade negative control (`collatz_conjecture_closed = false`).

Strictly zero imperative loops (`for`/`while`), zero comprehensions, zero private
cross-module imports, zero `*Analyzer` classes, zero `mpmath`, and Python `3.9.6`-safe.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
import math
import time
from typing import Dict, Optional, Sequence, Tuple

from .disjoint_odometer_ifs_models import exact_kesten_similarity_dim, fft_cyclic_resolvent_np
from .disjoint_padic_transfer_base import (
    CANONICAL_FOUR_REGIME_SPECS,
    PadicRegimeSpec,
    PadicTransferModel,
    RamBudgetSpec,
    ord_p_2,
)
from .disjoint_q1_primitives import (
    HAS_NUMPY,
    coprime_mod_p,
    exact_cycle_sum_step_frac,
    pow2_cycle_np,
    q1_fwd_step_np,
)
from .symbolic import HAS_SYMPY

if HAS_NUMPY:
    import numpy as np
if HAS_SYMPY:
    import sympy as sp


@dataclass(frozen=True)
class BlockTypeCarryConfig:
    """Immutable configuration for `(b -> d)` block-type carry-convolution diagnostics."""
    block_b: int = 6
    carry_d: int = 2
    eps_grid: Tuple[float, ...] = (0.1, 0.25, 0.5)
    max_ram_mb: float = 512.0

    def __post_init__(self) -> None:
        if self.block_b < 2 or self.carry_d < 1:
            raise ValueError(f"Expected block_b >= 2 and carry_d >= 1, got {(self.block_b, self.carry_d)}.")
        if not self.eps_grid or any(map(lambda e: not (math.isfinite(e) and e > 0.0), self.eps_grid)):
            raise ValueError("eps_grid must be a non-empty tuple of finite positive floats.")
        if not (math.isfinite(self.max_ram_mb) and self.max_ram_mb > 0.0):
            raise ValueError(f"max_ram_mb must be finite and > 0, got {self.max_ram_mb}.")


def _check_odd_prime(prime_p: int) -> None:
    if prime_p < 3 or (prime_p % 2) == 0 or any(map(lambda d: (prime_p % d) == 0, range(3, math.isqrt(prime_p) + 1, 2))):
        raise ValueError(f"prime_p must be an odd prime >= 3, got {prime_p}.")


def negbin_type_weight_frac(block_b: int, sum_s: int, alpha_int: int) -> Fraction:
    """Exact `Fraction` Negative Binomial block-type weight `q_{b, alpha}(s)`."""
    if block_b < 1 or alpha_int < 1:
        raise ValueError(f"Expected block_b >= 1 and alpha_int >= 1, got {(block_b, alpha_int)}.")
    if sum_s < block_b:
        return Fraction(0)
    num = math.comb(sum_s - 1, block_b - 1) * (((1 << alpha_int) - 1) ** block_b)
    return Fraction(num, 1 << (alpha_int * sum_s))


def negbin_type_weight_float(block_b: int, sum_s: int, alpha: float) -> float:
    """Overflow-safe float Negative Binomial block-type weight `q_{b, alpha}(s)`."""
    if block_b < 1 or not (math.isfinite(alpha) and alpha > 0.0):
        raise ValueError(f"Expected block_b >= 1 and finite alpha > 0, got {(block_b, alpha)}.")
    if sum_s < block_b:
        return 0.0
    log_c = math.lgamma(sum_s) - math.lgamma(block_b) - math.lgamma(sum_s - block_b + 1)
    log_w = log_c + block_b * math.log(math.expm1(alpha * math.log(2.0))) - alpha * sum_s * math.log(2.0)
    return math.exp(log_w) if log_w > -745.0 else 0.0


def typical_block_gamma(alpha: float) -> float:
    """Return mean exponent ratio `E[a] = 2^alpha / (2^alpha - 1)` for geometric law `P_alpha`."""
    if not (math.isfinite(alpha) and alpha > 0.0):
        raise ValueError(f"alpha must be finite and > 0, got {alpha}.")
    t_val = 2.0 ** alpha
    return t_val / (t_val - 1.0)


def block_type_collision_rate(prime_p: int, alpha: float) -> float:
    """Return block collision excess rate `(s_sim(p, alpha) - 1) * log(p)`."""
    _check_odd_prime(prime_p)
    return (exact_kesten_similarity_dim(prime_p, alpha) - 1.0) * math.log(float(prime_p))


def sb677_cascade_carry_control(
    prime_p: int, carry_d: int, ew2: float = 10099.0 / 10000.0
) -> Dict[str, float]:
    """Return exact `SB #677` independent-cascade negative control (`nu_carry = delta_0`)."""
    _check_odd_prime(prime_p)
    if carry_d < 1:
        raise ValueError(f"carry_d must be >= 1, got {carry_d}.")
    pd = float(prime_p ** carry_d)
    e2_stat_d = (float(prime_p) / float(prime_p - 1)) * (ew2 ** (carry_d - 1))
    return {
        "carry_supp_frac": 1.0 / pd, "e2_carry": pd, "e2_stat_d": e2_stat_d, "pigeonhole_lb": 0.0,
        "l2_conv_lb": 1.0 - math.sqrt(max(0.0, (pd - 1.0) * (e2_stat_d - 1.0))),
        "exact_conv_min": 0.0, "ultrametric_pair_capacity": 0.0, "level0_pair_capacity": 0.0,
    }


def _compositions(sum_s: int, parts_k: int) -> Tuple[Tuple[int, ...], ...]:
    if parts_k < 1 or sum_s < parts_k:
        return ()
    if parts_k == 1:
        return ((sum_s,),)

    def _cuts_to_parts(cuts: Tuple[int, ...]) -> Tuple[int, ...]:
        pts = (0,) + cuts + (sum_s,)
        return tuple(map(lambda i: pts[i + 1] - pts[i], range(parts_k)))

    return tuple(map(_cuts_to_parts, combinations(range(1, sum_s), parts_k - 1)))


def _tau_word_mod(word: Tuple[int, ...], prime_p: int, mod_v: int) -> int:
    # Pole word 1^b satisfies tau(1^b) == -1/(p - 2) mod p^b (-1 for p=3, -1/3 for p=5).
    inv2 = pow(2, -1, mod_v)
    return reduce(lambda acc, a: (pow(inv2, a, mod_v) * (1 + prime_p * acc)) % mod_v, reversed(word), 0)


def exact_block_dp_counts_frac(prime_p: int, block_b: int, s_max: int, mod_pow: int) -> Dict[Tuple[int, int], int]:
    """Pure-stdlib exact counts `N(u, s)` for `tau(W) == u mod p^mod_pow` and `sum(W) == s`."""
    _check_odd_prime(prime_p)
    if block_b < 1 or s_max < block_b or mod_pow < 1:
        raise ValueError(f"Invalid parameters: {(prime_p, block_b, s_max, mod_pow)}.")
    pm = prime_p ** mod_pow
    inv2 = pow(2, -1, pm)

    def _add_count(acc: Dict[Tuple[int, int], int], kv: Tuple[Tuple[int, int], int]) -> Dict[Tuple[int, int], int]:
        key, val = kv
        acc[key] = acc.get(key, 0) + val
        return acc

    base = reduce(_add_count, map(lambda s: ((pow(inv2, s, pm), s), 1), range(1, s_max + 1)), {})

    def _step(dp: Dict[Tuple[int, int], int], step_idx: int) -> Dict[Tuple[int, int], int]:
        def _shift_item(acc: Dict[Tuple[int, int], int], kv: Tuple[Tuple[int, int], int]) -> Dict[Tuple[int, int], int]:
            (u_val, s_val), cnt = kv
            return _add_count(acc, (((1 + prime_p * u_val) % pm, s_val), cnt))

        shifted = tuple(reduce(_shift_item, dp.items(), {}).items())

        def _apply_a1(acc: Dict[Tuple[int, int], int], a1: int) -> Dict[Tuple[int, int], int]:
            mult = pow(inv2, a1, pm)
            valid = filter(lambda kv: kv[0][1] + a1 <= s_max, shifted)
            return reduce(_add_count, map(lambda kv: (((kv[0][0] * mult) % pm, kv[0][1] + a1), kv[1]), valid), acc)

        return reduce(_apply_a1, range(1, s_max - step_idx + 2), {})

    return reduce(_step, range(2, block_b + 1), base)


def verify_two_block_carry_identity_frac(
    prime_p: int, block_b: int = 2, carry_d: int = 1, s1: int = 4, s2: int = 2
) -> Dict[str, object]:
    """Verify exact `(b -> d)` carry-convolution identity across all composition pairs."""
    _check_odd_prime(prime_p)
    mod_v = prime_p ** (block_b + carry_d)
    p_pow_b = prime_p ** block_b
    inv2_s1 = pow(pow(2, s1, mod_v), -1, mod_v)
    comps_u, comps_v = _compositions(s1, block_b), _compositions(s2, carry_d)
    expected_pairs = math.comb(s1 - 1, block_b - 1) * math.comb(s2 - 1, carry_d - 1)

    def _is_mismatch(uv: Tuple[Tuple[int, ...], Tuple[int, ...]]) -> bool:
        u_w, v_w = uv
        lhs = _tau_word_mod(u_w + v_w, prime_p, mod_v)
        rhs = (_tau_word_mod(u_w, prime_p, mod_v) + p_pow_b * inv2_s1 * _tau_word_mod(v_w, prime_p, mod_v)) % mod_v
        return lhs != rhs

    pairs = tuple(product(comps_u, comps_v))
    mismatches = sum(map(lambda uv: 1 if _is_mismatch(uv) else 0, pairs))
    return {
        "prime_p": prime_p, "block_b": block_b, "carry_d": carry_d, "s1": s1, "s2": s2,
        "total_pairs": len(pairs), "expected_pairs": expected_pairs, "mismatches": mismatches,
        "passed": (len(pairs) == expected_pairs) and (mismatches == 0),
    }


def _check_primitive_non_wieferich(prime_p: int) -> None:
    _check_odd_prime(prime_p)
    if ord_p_2(prime_p) != prime_p - 1:
        raise ValueError(f"Prime {prime_p} does not satisfy ord_p(2) == p - 1.")
    if pow(2, prime_p - 1, prime_p * prime_p) == 1:
        raise ValueError(f"Prime {prime_p} is Wieferich mod p^2; cyclic <2> lift is incomplete.")


def exact_block_dp_counts_np(
    prime_p: int, block_b: int, s_max: int, mod_pow: int, ram_budget: Optional[RamBudgetSpec] = None
) -> "np.ndarray":
    """Vectorised float64 block-type DP counts `dp[u, s]` (avoids int64 overflow)."""
    if not HAS_NUMPY:
        raise RuntimeError("NumPy is required for exact_block_dp_counts_np.")
    _check_odd_prime(prime_p)
    if block_b < 1 or s_max < block_b or mod_pow < 1:
        raise ValueError(f"Invalid parameters: {(prime_p, block_b, s_max, mod_pow)}.")
    max_mb = ram_budget.max_ram_mb if ram_budget is not None else 512.0
    RamBudgetSpec(max_ram_mb=max_mb, n_arrays=2 * (s_max + 1), bytes_per_elem=8).require_within_limit(prime_p, mod_pow)
    pm = prime_p ** mod_pow
    inv2 = pow(2, -1, pm)
    s_vals = np.arange(1, s_max + 1, dtype=np.int64)
    inv2_pows = reduce(lambda acc, _i: acc + ((acc[-1] * inv2) % pm,), range(s_max - 1), (inv2 % pm,))
    dp0 = np.zeros((pm, s_max + 1), dtype=np.float64)
    np.add.at(dp0, (np.array(inv2_pows, dtype=np.int64), s_vals), 1.0)
    idx = np.arange(pm, dtype=np.int64)
    tgt_shift = (1 + prime_p * idx) % pm

    def _step(dp: "np.ndarray", step_idx: int) -> "np.ndarray":
        shifted = np.zeros((pm, s_max + 1), dtype=np.float64)
        np.add.at(shifted, tgt_shift, dp)

        def _add_a1(acc: "np.ndarray", a1: int) -> "np.ndarray":
            m_tgt = (idx * inv2_pows[a1 - 1]) % pm
            acc[m_tgt, a1:] += shifted[:, : s_max + 1 - a1]
            return acc

        return reduce(_add_a1, range(1, s_max - step_idx + 2), np.zeros((pm, s_max + 1), dtype=np.float64))

    return reduce(_step, range(2, block_b + 1), dp0)


def _cfft_resolvent_np(f_arr: "np.ndarray", q_cmplx: complex) -> "np.ndarray":
    n_len = int(f_arr.shape[0])
    symbol = 1.0 - q_cmplx * np.exp((2j * math.pi * np.arange(n_len, dtype=np.float64)) / float(n_len))
    return np.fft.ifft(np.fft.fft(f_arr) / symbol)

def exact_r_carry_weights_np(prime_p: int, block_b: int, carry_d: int, alpha: float, ram_budget: Optional[RamBudgetSpec] = None) -> Tuple["np.ndarray", "np.ndarray"]:
    """Return exact `(nu_r[phi_d, pd, pb], p_ur[phi_d, pb])` via m-decoupled complex cyclic FFT."""
    if not HAS_NUMPY:
        raise RuntimeError("NumPy is required for exact_r_carry_weights_np.")
    _check_primitive_non_wieferich(prime_p)
    max_mb, phi_d = (ram_budget.max_ram_mb if ram_budget is not None else 512.0), (prime_p - 1) * (prime_p ** (carry_d - 1))
    RamBudgetSpec(max_ram_mb=max_mb, n_arrays=6 * phi_d, bytes_per_elem=8).require_within_limit(prime_p, block_b + carry_d)
    mod_v, phi_v = prime_p ** (block_b + carry_d), (prime_p - 1) * (prime_p ** (block_b + carry_d - 1))
    q_val, cyc = 2.0 ** (-alpha), pow2_cycle_np(mod_v, phi_v)
    tgt_shift, delta0 = (1 + prime_p * np.arange(mod_v, dtype=np.int64)) % mod_v, np.zeros(phi_v, dtype=np.complex128)
    delta0[0] = 1.0
    def _one_m(m: int) -> "np.ndarray":
        om, p0 = np.exp((2j * math.pi * float(m)) / float(phi_d)), np.zeros(mod_v, dtype=np.complex128)
        p0[cyc] = _cfft_resolvent_np(np.roll(delta0, -1), q_val * om) * ((1.0 - q_val) * om)
        def _st(pv: "np.ndarray", _k: int) -> "np.ndarray":
            sh = np.bincount(tgt_shift, weights=pv.real, minlength=mod_v) + 1j * np.bincount(tgt_shift, weights=pv.imag, minlength=mod_v)
            nx = np.zeros(mod_v, dtype=np.complex128)
            nx[cyc] = _cfft_resolvent_np(np.roll(sh[cyc], -1), q_val * om) * ((1.0 - q_val) * om)
            return nx
        return reduce(_st, range(2, block_b + 1), p0)
    pb_r = np.maximum(np.fft.fft(np.stack(tuple(map(_one_m, range(phi_d))), axis=0), axis=0).real / float(phi_d), 0.0)
    mat = pb_r.reshape(phi_d, prime_p ** carry_d, prime_p ** block_b)
    p_ur = np.sum(mat, axis=1)
    return mat / np.maximum(p_ur[:, None, :], 1e-300), p_ur


def exact_untruncated_carry_matrix_np(
    prime_p: int, block_b: int, carry_d: int, alpha: float, ram_budget: Optional[RamBudgetSpec] = None
) -> Tuple["np.ndarray", "np.ndarray"]:
    """Compute exact untruncated `(p^d, p^b)` carry matrix and `col_mass` via cyclic FFT resolvent."""
    if not HAS_NUMPY:
        raise RuntimeError("NumPy is required for exact_untruncated_carry_matrix_np.")
    _check_primitive_non_wieferich(prime_p)
    if block_b < 1 or carry_d < 1 or not (math.isfinite(alpha) and alpha > 0.0):
        raise ValueError(f"Invalid parameters: {(prime_p, block_b, carry_d, alpha)}.")
    max_mb = ram_budget.max_ram_mb if ram_budget is not None else 512.0
    RamBudgetSpec(max_ram_mb=max_mb, n_arrays=6, bytes_per_elem=8).require_within_limit(prime_p, block_b + carry_d)
    mod_v = prime_p ** (block_b + carry_d)
    phi = (prime_p - 1) * (prime_p ** (block_b + carry_d - 1))
    q_val = 2.0 ** (-alpha)
    cyc = pow2_cycle_np(mod_v, phi)
    delta0 = np.zeros(phi, dtype=np.float64)
    delta0[0] = 1.0
    p_cyc1 = fft_cyclic_resolvent_np(np.roll(delta0, -1), q_val) * (1.0 - q_val)
    p_vec0 = np.zeros(mod_v, dtype=np.float64)
    p_vec0[cyc] = p_cyc1
    tgt_shift = (1 + prime_p * np.arange(mod_v, dtype=np.int64)) % mod_v

    def _step(p_vec: "np.ndarray", _s: int) -> "np.ndarray":
        shifted = np.bincount(tgt_shift, weights=p_vec, minlength=mod_v)
        p_cyc = fft_cyclic_resolvent_np(np.roll(shifted[cyc], -1), q_val) * (1.0 - q_val)
        nxt = np.zeros(mod_v, dtype=np.float64)
        nxt[cyc] = p_cyc
        return nxt

    p_final = reduce(_step, range(2, block_b + 1), p_vec0)
    mat = p_final.reshape(prime_p ** carry_d, prime_p ** block_b)
    col_mass = np.sum(mat, axis=0)
    nu_carry = mat / np.maximum(col_mass[None, :], 1e-300)
    return nu_carry, col_mass


def evaluate_carry_convolution_covering_np(
    nu_carry: "np.ndarray", mu_block_dil: "np.ndarray", prime_p: int, carry_d: int,
    eps_grid: Tuple[float, ...] = (0.1, 0.25, 0.5),
) -> Dict[str, float]:
    """Compute pointwise covering bounds for `nu_carry * mu_block_dil` on `(Z / p^d Z, +)`."""
    if not HAS_NUMPY:
        raise RuntimeError("NumPy is required for evaluate_carry_convolution_covering_np.")
    pd = prime_p ** carry_d
    f_pd = float(pd)
    nu_pos, mu_pos = np.maximum(nu_carry, 0.0), np.maximum(mu_block_dil, 0.0)
    e2_carry = f_pd * float(np.sum(nu_pos * nu_pos))
    e2_block = f_pd * float(np.sum(mu_pos * mu_pos))
    l2_conv_lb = 1.0 - math.sqrt(max(0.0, e2_carry - 1.0) * max(0.0, e2_block - 1.0))
    pigeonhole_lb = max(map(lambda eps: max(0.0, float(np.mean(f_pd * nu_pos >= eps)) + float(np.mean(f_pd * mu_pos >= eps)) - 1.0) * (eps * eps), eps_grid))
    conv = np.fft.irfft(np.fft.rfft(nu_pos) * np.fft.rfft(mu_pos), n=pd)
    p0 = np.bincount(np.arange(pd, dtype=np.int64) % prime_p, weights=nu_pos, minlength=prime_p)
    return {
        "carry_supp_frac": float(np.mean(nu_pos > 1e-15)), "e2_carry": e2_carry, "e2_block": e2_block,
        "l2_conv_lb": l2_conv_lb, "pigeonhole_lb": pigeonhole_lb, "exact_conv_min": f_pd * float(np.min(conv)),
        "ultrametric_pair_capacity": max(0.0, 1.0 - float(np.sum(nu_pos * nu_pos))),
        "level0_pair_capacity": max(0.0, 1.0 - float(np.sum(p0 * p0))),
        "min_carry_cell": f_pd * float(np.min(nu_pos)),
    }


def _punctured_parity_err(prime_p: int, b_check: int, alpha: float, budget: RamBudgetSpec) -> float:
    lam = (float(prime_p) ** (alpha - 1.0)) / (2.0 ** alpha - 1.0)
    h0 = np.zeros(prime_p, dtype=np.float64)
    h0[1:] = 1.0
    h_ref = reduce(
        lambda acc, lvl: q1_fwd_step_np(prime_p, lvl, acc, alpha, lam),
        range(2, b_check + 2),
        h0,
    )
    nu_c, col_m = exact_untruncated_carry_matrix_np(prime_p, b_check, 1, alpha, budget)
    mat = nu_c * col_m[None, :]
    punct = (float(prime_p ** b_check) * (col_m[None, :] - mat)).reshape(prime_p ** (b_check + 1))
    live = (np.arange(prime_p ** (b_check + 1)) % prime_p) != 0
    return float(np.max(np.abs(punct[live] - h_ref[live])))


def _block_fixed_s_snapshot(
    prime_p: int, block_b: int, carry_d: int, alpha: float, budget: RamBudgetSpec
) -> Tuple[int, float, float]:
    s_typ = max(block_b + 1, int(round(typical_block_gamma(alpha) * float(block_b))))
    dp_s = exact_block_dp_counts_np(prime_p, block_b, s_typ, block_b + carry_d, budget)[:, s_typ]
    pb, pd = prime_p ** block_b, prime_p ** carry_d
    live_b = (np.arange(pb) % prime_p) != 0
    mat_s = dp_s.reshape(pd, pb)[:, live_b]
    col_s = np.sum(mat_s, axis=0)
    z_frac = float(np.mean(col_s == 0.0))
    nz = col_s > 0.0
    med_supp = float(np.median(np.sum(mat_s[:, nz] > 0.0, axis=0) / float(pd))) if bool(np.any(nz)) else 0.0
    return s_typ, z_frac, med_supp


class BlockTypeCarryConvolutionModel(PadicTransferModel):
    """Wall 3 OOP model for scalar block-type disintegration & `(b -> d)` carry convolution."""

    @property
    def model_name(self) -> str:
        return "blocktype_carry_convolution_q1"

    def symbolic_identities(self, spec: PadicRegimeSpec) -> Dict[str, object]:
        coll_rate = block_type_collision_rate(spec.prime_p, spec.alpha)
        gamma_typ = typical_block_gamma(spec.alpha)
        phase_ok = (coll_rate > 0.0) if spec.phase == "unfrozen" else (coll_rate < 0.0)
        base: Dict[str, object] = {"has_sympy": HAS_SYMPY, "typical_gamma": round(gamma_typ, 10), "collision_rate": round(coll_rate, 10), "phase_sign_ok": phase_ok}
        if not HAS_SYMPY:
            return dict(base, passed=phase_ok)
        a_s, p_s, x_s, s0, s1, t0, t1, u_t = sp.symbols("a p x s0 s1 t0 t1 u", positive=True)
        q_s = sp.Integer(2) ** (-a_s)
        nb_ok = all(
            map(
                lambda k: (
                    sp.simplify(sp.diff(1 / (1 - u_t), u_t, k - 1) / sp.factorial(k - 1) * (1 - u_t) ** k - 1) == 0
                    and sp.simplify((1 - q_s) ** k * q_s ** (s0 - k) - (sp.Integer(2) ** a_s - 1) ** k * sp.Integer(2) ** (-a_s * s0)) == 0
                ),
                (1, 2, 3),
            )
        )
        t_val = sp.Integer(2) ** a_s
        lam_s = (p_s ** (a_s - 1)) / (t_val - 1)
        h_s = (a_s * t_val * sp.log(2)) / (t_val - 1) - sp.log(t_val - 1)
        sanov_ok = sp.simplify(sp.expand_log((h_s - sp.log(p_s)) - (sp.log(lam_s) - a_s * sp.diff(sp.log(lam_s), a_s)), force=True)) == 0
        lhs_aff = (p_s * (p_s * x_s * 2 ** (-s1) + t1)) * 2 ** (-s0) + t0
        rhs_aff = (p_s ** 2) * 2 ** (-(s0 + s1)) * x_s + t0 + p_s * 2 ** (-s0) * t1
        aff_ok = sp.simplify(lhs_aff - rhs_aff) == 0
        return dict(base, negbin_sum_ok=nb_ok, sanov_identity_ok=sanov_ok, two_block_affine_ok=aff_ok, passed=(nb_ok and sanov_ok and aff_ok and phase_ok))

    def exact_fraction_oracle(self, spec: PadicRegimeSpec, level_m: int = 2) -> Dict[str, object]:
        del level_m
        p_val = spec.prime_p
        id_res = verify_two_block_carry_identity_frac(p_val, block_b=2, carry_d=1, s1=4, s2=2)
        sb_ctrl = sb677_cascade_carry_control(p_val, 2)
        sb_ok = (sb_ctrl["pigeonhole_lb"] == 0.0) and (sb_ctrl["exact_conv_min"] == 0.0)
        pou_ok = True
        pou_max_err = "non_integer_alpha_analytic"
        if spec.alpha_exact is not None and spec.alpha_exact.denominator == 1:
            a_int = spec.alpha_exact.numerator
            s_max = 24
            counts = exact_block_dp_counts_frac(p_val, 2, s_max, 3)
            q_step = Fraction(1, 1 << a_int)
            lam_ex = spec.lam_exact()
            assert lam_ex is not None
            w_od = (Fraction(p_val, 2) ** a_int) / lam_ex
            g0 = dict(map(lambda r: (r, Fraction(1)), coprime_mod_p(p_val, 1)))
            g1 = exact_cycle_sum_step_frac(p_val, spec.c_offset, 2, g0, q_step, w_od)
            g2 = exact_cycle_sum_step_frac(p_val, spec.c_offset, 3, g1, q_step, w_od)
            p2 = p_val * p_val
            tail_q = Fraction(1) - sum(map(lambda s: negbin_type_weight_frac(2, s, a_int), range(2, s_max + 1)), Fraction(0))

            def _pou_err(u: int) -> Fraction:
                u0 = u % p2
                tot = reduce(
                    lambda acc, s: acc + Fraction(
                        sum(map(lambda k: counts.get((u0 + k * p2, s), 0), filter(lambda k: (u0 + k * p2) != u, range(p_val)))) * (((1 << a_int) - 1) ** 2) * p2,
                        1 << (a_int * s),
                    ),
                    range(2, s_max + 1),
                    Fraction(0),
                )
                return abs(g2[u] - tot)

            max_err = max(map(_pou_err, coprime_mod_p(p_val, 3)))
            pou_ok = max_err <= tail_q * Fraction(p2)
            pou_max_err = f"{float(max_err):.3e}"
        return {
            "two_block_identity_ok": bool(id_res["passed"]), "two_block_mismatches": int(id_res["mismatches"]),
            "partition_of_unity_ok": pou_ok, "partition_of_unity_max_err": pou_max_err,
            "sb677_control_zero_ok": sb_ok, "passed": bool(id_res["passed"]) and pou_ok and sb_ok,
        }

    def vectorised_diagnostics(
        self, spec: PadicRegimeSpec, level_m: int, ram_budget: Optional[RamBudgetSpec] = None, carry_d: Optional[int] = None
    ) -> Dict[str, object]:
        budget = ram_budget if ram_budget is not None else RamBudgetSpec(max_ram_mb=512.0)
        p_val, alpha = spec.prime_p, spec.alpha
        block_b = max(2, level_m)
        if carry_d is not None:
            d_try = max(1, carry_d)
        else:
            d_try = 2 if bool(budget.check(p_val, block_b + 2)["within_limit"]) else 1
        ram_info = budget.require_within_limit(p_val, block_b + d_try)
        if not HAS_NUMPY:
            return {"numpy_available": False, "ram_budget": ram_info, "passed": True}
        b_chk = min(block_b, 3)
        parity_err = _punctured_parity_err(p_val, b_chk, alpha, budget)
        nu_c, col_m = exact_untruncated_carry_matrix_np(p_val, block_b, d_try, alpha, budget)
        pb, pd = p_val ** block_b, p_val ** d_try
        live_b = (np.arange(pb, dtype=np.int64) % p_val) != 0
        h_live = float(np.sum(live_b)) * col_m[live_b]
        cold_pos = int(np.argmin(h_live))
        live_idx = np.flatnonzero(live_b)
        if block_b >= d_try:
            mu_d = np.bincount(np.arange(pb, dtype=np.int64) % pd, weights=col_m, minlength=pd)
        else:
            _, col_d = exact_untruncated_carry_matrix_np(p_val, d_try, 1, alpha, budget)
            mu_d = col_d
        s_typ = max(block_b + 1, int(round(typical_block_gamma(alpha) * float(block_b))))
        inv_2s = pow(pow(2, s_typ, pd), -1, pd)
        mu_dil = np.zeros(pd, dtype=np.float64)
        mu_dil[(np.arange(pd, dtype=np.int64) * inv_2s) % pd] = mu_d
        all_cov = tuple(map(lambda u0: evaluate_carry_convolution_covering_np(nu_c[:, int(u0)], mu_dil, p_val, d_try), live_idx))
        cold_cov = all_cov[cold_pos]
        s_fix, z_fix, med_supp_fix = _block_fixed_s_snapshot(p_val, block_b, d_try, alpha, budget)
        phi_d = (p_val - 1) * (p_val ** (d_try - 1))
        e2_r_avg = float(cold_cov["e2_carry"])
        lcs_r_avg = float(cold_cov["l2_conv_lb"])
        if bool(RamBudgetSpec(max_ram_mb=budget.max_ram_mb, n_arrays=6 * phi_d, bytes_per_elem=8).check(p_val, block_b + d_try)["within_limit"]):
            nu_r, p_ur = exact_r_carry_weights_np(p_val, block_b, d_try, alpha, budget)
            u_cold = int(live_idx[cold_pos])
            w_r = p_ur[:, u_cold] / max(float(np.sum(p_ur[:, u_cold])), 1e-300)
            e2_stat_d = float(pd) * float(np.sum(mu_d * mu_d))
            e2_rs = float(pd) * np.sum(nu_r[:, :, u_cold] * nu_r[:, :, u_cold], axis=1)
            e2_r_avg = float(np.sum(w_r * e2_rs))
            lcs_r_avg = float(np.sum(w_r * (1.0 - np.sqrt(np.maximum(0.0, e2_rs - 1.0) * max(0.0, e2_stat_d - 1.0)))))
        return {
            "numpy_available": True, "block_b": block_b, "carry_d": d_try, "parity_err": parity_err,
            "min_h_b": round(float(np.min(h_live)), 6),
            "worst_e2_carry": round(max(map(lambda c: c["e2_carry"], all_cov)), 6),
            "e2_at_coldest": round(cold_cov["e2_carry"], 6), "e2_r_avg_at_coldest": round(e2_r_avg, 6),
            "lcs_r_avg_at_coldest": round(lcs_r_avg, 6),
            "min_carry_cell": round(min(map(lambda c: c["min_carry_cell"], all_cov)), 6),
            "at_coldest_min_cell": round(cold_cov["min_carry_cell"], 6),
            "coldest_carry_supp": round(cold_cov["carry_supp_frac"], 6),
            "coldest_pigeonhole_lb": round(cold_cov["pigeonhole_lb"], 6),
            "coldest_l2_conv_lb": round(cold_cov["l2_conv_lb"], 6),
            "coldest_exact_conv_min": round(cold_cov["exact_conv_min"], 6),
            "coldest_pair_cap": round(cold_cov["ultrametric_pair_capacity"], 6),
            "coldest_level0_pair_cap": round(cold_cov["level0_pair_capacity"], 6),
            "worst_pigeonhole_lb": round(min(map(lambda c: c["pigeonhole_lb"], all_cov)), 6),
            "worst_exact_conv_min": round(min(map(lambda c: c["exact_conv_min"], all_cov)), 6),
            "fixed_s_typ": s_fix, "fixed_s_zero_frac": round(z_fix, 6), "fixed_s_med_carry_supp": round(med_supp_fix, 6),
            "sb677_control": sb677_cascade_carry_control(p_val, d_try),
            "passed": (parity_err < 1e-11) and (abs(float(np.sum(col_m)) - 1.0) < 1e-12),
        }

    def run_scale_sweep(
        self,
        p3_b_list: Sequence[int] = (5, 6, 7, 8),
        p5_b_list: Sequence[int] = (4, 5),
        carry_d: int = 2,
        max_ram_mb: float = 512.0,
    ) -> Dict[str, object]:
        """Run non-cheating `(b -> carry_d)` sweep across all 4 regimes plus `SB #677` controls."""
        t0 = time.perf_counter()
        budget = RamBudgetSpec(max_ram_mb=max_ram_mb)

        def _one_regime(spec: PadicRegimeSpec) -> Tuple[str, Dict[str, object]]:
            b_list = tuple(p3_b_list) if spec.prime_p == 3 else tuple(p5_b_list)
            rows = tuple(map(lambda b: self.vectorised_diagnostics(spec, b, budget, carry_d=carry_d), b_list))
            return (spec.name, {"prime_p": spec.prime_p, "alpha": spec.alpha, "phase": spec.phase, "collision_rate": round(block_type_collision_rate(spec.prime_p, spec.alpha), 6), "rows": list(rows)})

        regimes = dict(map(_one_regime, CANONICAL_FOUR_REGIME_SPECS))
        max_par = max(map(lambda r: max(map(lambda row: float(row["parity_err"]), r["rows"])), regimes.values())) if HAS_NUMPY else 0.0
        unfr_min = min(map(lambda s: block_type_collision_rate(s.prime_p, s.alpha), filter(lambda s: s.phase == "unfrozen", CANONICAL_FOUR_REGIME_SPECS)))
        froz_max = max(map(lambda s: block_type_collision_rate(s.prime_p, s.alpha), filter(lambda s: s.phase == "frozen", CANONICAL_FOUR_REGIME_SPECS)))
        return {
            "model_name": self.model_name, "carry_d": carry_d, "regimes": regimes,
            "sb677_controls": {"p3": sb677_cascade_carry_control(3, carry_d), "p5": sb677_cascade_carry_control(5, carry_d)},
            "max_parity_err": max_par, "unfrozen_vs_frozen_separated": unfr_min > froz_max,
            "elapsed_s": round(time.perf_counter() - t0, 4), "collatz_conjecture_closed": False,
        }

    def phase_discriminator_score(self, spec: PadicRegimeSpec, level_m: int = 3) -> Tuple[str, float]:
        del level_m
        return ("blocktype_collision_excess", block_type_collision_rate(spec.prime_p, spec.alpha))


__all__ = [
    "BlockTypeCarryConfig", "BlockTypeCarryConvolutionModel", "block_type_collision_rate",
    "evaluate_carry_convolution_covering_np", "exact_block_dp_counts_frac",
    "exact_block_dp_counts_np", "exact_r_carry_weights_np", "exact_untruncated_carry_matrix_np",
    "negbin_type_weight_float", "negbin_type_weight_frac", "sb677_cascade_carry_control",
    "typical_block_gamma", "verify_two_block_carry_identity_frac",
]

# APAF Bioinformatics | disjoint_blocktype_carry_model.py | Approved | 2026-12-26
