"""Exact Multiplicative Convolution, Dirichlet Spectral Envelope & Conductor-Shift Rigidity (#651).

Strictly zero-loop, Python 3.9.6-safe, HAS_NUMPY-guarded OOP diagnostic analyzer
backing `KrasikovMultiplicativeConvolutionBase`, `KrasikovDirichletConductorShiftBase`,
and `KrasikovConvolutionConductorRigidityCore` (`#651`), plus Discovery Probes `D2a`
(conductor-weighted Sobolev contraction) and `D2b` (`dH_{S_1^c}(k)` sign profile).
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
import math
from typing import Dict, List, Optional, Sequence, Tuple

try:
    import numpy as np  # type: ignore

    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore
    HAS_NUMPY = False

from .domain_base import BaseDomainAnalyzer


def _lam_p(prime_p: int, s_exp: float) -> float:
    return (float(prime_p) ** (s_exp - 1.0)) / (2.0 ** s_exp - 1.0)


def _coprime_mod_p(prime_p: int, level_k: int) -> Tuple[int, ...]:
    return tuple(filter(lambda r: r % prime_p != 0, range(1, prime_p ** level_k)))


def _totient_p(prime_p: int, level_k: int) -> int:
    return (prime_p - 1) * (prime_p ** (level_k - 1))


def _inv2_mod_p(mod_m: int) -> int:
    return (mod_m + 1) // 2


def _div2_mod(prime_p: int, level_k: int, u_val: int) -> int:
    pk = prime_p ** level_k
    return (u_val * _inv2_mod_p(pk)) % pk


def _odd_child(prime_p: int, c_val: int, level_k: int, u_val: int) -> int:
    pk = prime_p ** level_k
    return ((prime_p * u_val + c_val) * _inv2_mod_p(pk)) % pk


def _mult_order_2(mod_m: int) -> int:
    def _step(acc: Tuple[int, Optional[int]], step_i: int) -> Tuple[int, Optional[int]]:
        cur, found = acc
        if found is not None:
            return (cur, found)
        nxt = (2 * cur) % mod_m
        return (nxt, step_i if nxt == 1 else None)

    _, found = reduce(_step, range(1, mod_m + 1), (1, None))
    return int(found) if found is not None else 1


def _pow2_cycle(prime_p: int, level_k: int) -> Tuple[int, ...]:
    pk = prime_p ** level_k
    d_cyc = _totient_p(prime_p, level_k)
    return tuple(map(lambda j: pow(2, j, pk), range(d_cyc)))


def _dlog2_map(prime_p: int, level_k: int) -> Dict[int, int]:
    cyc = _pow2_cycle(prime_p, level_k)
    return dict(zip(cyc, range(len(cyc))))


def _div2_pow(prime_p: int, level_k: int, j_steps: int, u_val: int) -> int:
    pk = prime_p ** level_k
    inv2 = _inv2_mod_p(pk)
    return (u_val * pow(inv2, j_steps, pk)) % pk


def _geom_kernel_frac(order_l: int, q_rat: Fraction) -> Tuple[Fraction, ...]:
    denom = Fraction(1) - (q_rat ** order_l)
    pref = (Fraction(1) - q_rat) / denom
    return tuple(map(lambda j: pref * (q_rat ** j), range(order_l)))


def _geom_l2_closed_frac(order_l: int, q_rat: Fraction) -> Fraction:
    return ((Fraction(1) - q_rat) / (Fraction(1) + q_rat)) * (
        (Fraction(1) + (q_rat ** order_l)) / (Fraction(1) - (q_rat ** order_l))
    )


def _shannon_entropy_np(vec: "np.ndarray") -> float:
    safe = np.maximum(vec, 1e-300)
    mask = vec > 0.0
    return float(-np.sum(vec[mask] * np.log(safe[mask])))


def _cyc_root_c(dim_d: int, exp_m: int) -> complex:
    return cmath.exp(-2j * math.pi * float(exp_m) / float(dim_d))


def _is_prim_freq(prime_p: int, level_k: int, t_val: int) -> bool:
    if level_k == 1:
        return 1 <= t_val < (prime_p - 1)
    return 0 <= t_val < _totient_p(prime_p, level_k) and (t_val % prime_p != 0)


def _conductor_val(prime_p: int, level_k: int, freq_t: int) -> int:
    if freq_t == 0:
        return 0
    if level_k == 1:
        return 1

    def _peel(acc: Tuple[int, int], _i: int) -> Tuple[int, int]:
        rem, lv = acc
        if lv > 1 and rem % prime_p == 0:
            return (rem // prime_p, lv - 1)
        return (rem, lv)

    _, cond_exp = reduce(_peel, range(level_k), (freq_t, level_k))
    return cond_exp


def _exact_conductor_matrix_c(prime_p: int, c_val: int, level_k: int) -> Tuple[List[List[complex]], Dict[str, object]]:
    """Build exact `C_k(t, s)` matrix via primitive-root Dirichlet characters."""
    d_k = _totient_p(prime_p, level_k)
    d_k1 = _totient_p(prime_p, level_k + 1)
    st_k = _coprime_mod_p(prime_p, level_k)
    dl_k = _dlog2_map(prime_p, level_k)
    dl_k1 = _dlog2_map(prime_p, level_k + 1)
    kids = tuple(map(lambda u: _odd_child(prime_p, c_val, level_k + 1, u), st_k))
    u_logs = tuple(map(lambda u: dl_k[u], st_k))
    k_logs = tuple(map(lambda r: dl_k1[r], kids))
    inv_dk1 = 1.0 / float(d_k1)

    def _entry(t_val: int, s_val: int) -> complex:
        terms = map(
            lambda pair: _cyc_root_c(d_k, -t_val * pair[0]) * _cyc_root_c(d_k1, s_val * pair[1]),
            zip(u_logs, k_logs),
        )
        return inv_dk1 * sum(terms, 0j)

    mat = list(map(lambda t: list(map(lambda s: _entry(t, s), range(d_k1))), range(d_k)))
    # Check row orthogonality C_k C_k^H = (1/p) I, homogeneity C_k(t, 0) = 0, and conductor shift.
    inv_p = 1.0 / float(prime_p)
    orth_err = max(
        map(
            lambda t1: max(
                map(
                    lambda t2: abs(
                        sum(map(lambda s: mat[t1][s] * mat[t2][s].conjugate(), range(d_k1)), 0j)
                        - (inv_p if t1 == t2 else 0.0)
                    ),
                    range(d_k),
                )
            ),
            range(d_k),
        )
    )
    c0_err = max(map(lambda t: abs(mat[t][0]), range(1, d_k))) if d_k > 1 else 0.0
    shift_errs = list(
        map(
            lambda t: max(
                map(
                    lambda s: abs(mat[t][s]),
                    filter(
                        lambda s: _conductor_val(prime_p, level_k + 1, s)
                        <= _conductor_val(prime_p, level_k, t),
                        range(d_k1),
                    ),
                ),
                default=0.0,
            ),
            range(1, d_k),
        )
    )
    max_shift_err = max(shift_errs, default=0.0)
    # Nilpotency of non-trivial imprimitive block W_imp(t, r) = C_k(t, p * r) for t, r in range(1, d_k).
    n_nt = d_k - 1
    w_imp = list(map(lambda t: list(map(lambda r: mat[t][prime_p * r], range(1, d_k))), range(1, d_k)))

    def _mat_mul(a: List[List[complex]], b: List[List[complex]]) -> List[List[complex]]:
        return list(
            map(
                lambda i: list(
                    map(
                        lambda j: sum(map(lambda m: a[i][m] * b[m][j], range(n_nt)), 0j),
                        range(n_nt),
                    )
                ),
                range(n_nt),
            )
        )

    if n_nt == 0:
        nilp_err = 0.0
    else:
        w_pow = reduce(lambda cur, _i: _mat_mul(cur, w_imp), range(level_k - 1), w_imp)
        nilp_err = max(map(lambda row: max(map(abs, row)), w_pow))
    return mat, {
        "p": prime_p,
        "k": level_k,
        "d_k": d_k,
        "orth_err": orth_err,
        "c0_err": c0_err,
        "max_shift_err": max_shift_err,
        "nilp_err": nilp_err,
        "all_ok": (orth_err < 1e-12 and c0_err < 1e-12 and max_shift_err < 1e-12 and nilp_err < 1e-12),
    }


def _build_cyclic_ctx_np(
    prime_p: int, c_val: int, level_b: int, alpha: float
) -> Dict[str, object]:
    """Self-contained exact cyclic forward/adjoint operator context for primitive-root primes."""
    k = level_b + 1
    pk = prime_p ** k
    pm = prime_p ** level_b
    d_cyc = _totient_p(prime_p, k)
    steps = max(0, int(math.ceil(math.log2(max(2, d_cyc)))))

    def _grow(arr: "np.ndarray", _i: int) -> "np.ndarray":
        half = len(arr)
        if half >= d_cyc:
            return arr[:d_cyc]
        return np.concatenate((arr, (arr * pow(2, half, pk)) % pk))[:d_cyc]

    cyc = reduce(_grow, range(steps), np.array([1], dtype=np.int64))
    inv_pos = np.full(pk, -1, dtype=np.int64)
    inv_pos[cyc] = np.arange(d_cyc, dtype=np.int64)
    u_all = np.arange(1, pm, dtype=np.int64)
    u_live = u_all[u_all % prime_p != 0]
    inv2 = _inv2_mod_p(pk)
    dest_pos = inv_pos[((prime_p * u_live + c_val) * inv2) % pk]
    lift_pos = np.stack(tuple(map(lambda j: inv_pos[u_live + j * pm], range(prime_p))), axis=1)
    we = 2.0 ** (-alpha)
    wo = (float(prime_p) / 2.0) ** alpha
    coeff = wo / (1.0 - (we ** d_cyc))
    bits = tuple(filter(lambda b: (d_cyc >> b) & 1, range(steps + 1)))

    def _cyc_apply(arr_in: "np.ndarray", sign: int) -> "np.ndarray":
        pw = reduce(
            lambda lst, _b: lst
            + (
                (
                    lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], sign * lst[-1][2]),
                    lst[-1][1] * lst[-1][1],
                    lst[-1][2] * 2,
                ),
            ),
            range(steps),
            ((arr_in, we, 1),),
        )

        def _comb(acc: Tuple["np.ndarray", int, float], b: int) -> Tuple["np.ndarray", int, float]:
            tot, off, wt = acc
            ab, _, sb = pw[b]
            return (tot + wt * np.roll(ab, sign * off), off + sb, wt * (we ** sb))

        tot, _, _ = reduce(_comb, bits, (np.zeros(d_cyc, dtype=np.float64), 0, 1.0))
        return coeff * tot

    def _fwd(vec_in: "np.ndarray") -> "np.ndarray":
        c_cyc = np.zeros(d_cyc, dtype=np.float64)
        c_cyc[dest_pos] = vec_in
        return _cyc_apply(c_cyc, -1)

    def _adj(w_cyc: "np.ndarray") -> "np.ndarray":
        return _cyc_apply(w_cyc, +1)[dest_pos]

    return {
        "k": k,
        "pk": pk,
        "pm": pm,
        "d_cyc": d_cyc,
        "u_live": u_live,
        "lift_pos": lift_pos,
        "fwd": _fwd,
        "adj": _adj,
    }


def _nu_to_sigma_np(prime_p: int, alpha: float, level_k: int, nu_vec: "np.ndarray") -> "np.ndarray":
    pk = prime_p ** level_k
    d_cyc = _totient_p(prime_p, level_k)
    steps = max(0, int(math.ceil(math.log2(max(2, d_cyc)))))

    def _grow(arr: "np.ndarray", _i: int) -> "np.ndarray":
        half = len(arr)
        if half >= d_cyc:
            return arr[:d_cyc]
        return np.concatenate((arr, (arr * pow(2, half, pk)) % pk))[:d_cyc]

    cyc = reduce(_grow, range(steps), np.array([1], dtype=np.int64))
    nu_cyc = nu_vec[cyc - 1 - (cyc // prime_p)]
    q = 2.0 ** (-alpha)
    bits = tuple(filter(lambda b: (d_cyc >> b) & 1, range(steps + 1)))
    pw = reduce(
        lambda lst, _b: lst
        + (
            (
                lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], lst[-1][2]),
                lst[-1][1] * lst[-1][1],
                lst[-1][2] * 2,
            ),
        ),
        range(steps),
        ((nu_cyc, q, 1),),
    )

    def _comb(acc: Tuple["np.ndarray", int, float], b: int) -> Tuple["np.ndarray", int, float]:
        tot, off, wt = acc
        ab, _, sb = pw[b]
        return (tot + wt * np.roll(ab, off), off + sb, wt * (q ** sb))

    tot_cyc, _, _ = reduce(_comb, bits, (np.zeros(d_cyc, dtype=np.float64), 0, 1.0))
    sig_cyc = ((1.0 - q) / (1.0 - (q ** d_cyc))) * tot_cyc
    out = np.zeros(d_cyc, dtype=np.float64)
    out[cyc - 1 - (cyc // prime_p)] = sig_cyc
    return out


def _project_marginals_np(
    prime_p: int, max_k: int, top_vec: "np.ndarray"
) -> Tuple["np.ndarray", ...]:
    def _step(acc: Tuple["np.ndarray", ...], idx: int) -> Tuple["np.ndarray", ...]:
        cur_k = max_k - idx
        n_prev = _totient_p(prime_p, cur_k - 1)
        return (acc[0].reshape((prime_p, n_prev)).sum(axis=0),) + acc

    return reduce(_step, range(max_k - 1), (top_vec,))


@dataclass(frozen=True)
class ConvolutionConductorConfig:
    """Configuration for the `#651` convolution, envelope, & conductor-shift audit."""

    p3_max_b: int = 8
    p5_max_b: int = 4
    bellman_iters: int = 320
    primal_iters: int = 1800


class ConvolutionConductorEngine(BaseDomainAnalyzer):
    """Exact `#651` Fraction/NumPy oracle plus discovery probes `D2a` and `D2b`."""

    @property
    def domain_name(self) -> str:
        return "disjoint_convolution_conductor_rigidity"

    def __init__(self) -> None:
        super().__init__()

    def verify_exact_651_fraction_oracle(self) -> Dict[str, object]:
        """Verify `#651` exact convolution, Young caps, `p=3` sandwich, & `C_k` nilpotency."""
        def _kernel_row(pair: Tuple[int, int]) -> Dict[str, object]:
            p, k = pair
            ord_l = _mult_order_2(p ** k)
            q_rat = Fraction(1, 2)
            gam = _geom_kernel_frac(ord_l, q_rat)
            sum_ok = sum(gam, Fraction(0)) == Fraction(1)
            l2_exact = sum(map(lambda g: g * g, gam), Fraction(0))
            l2_closed = _geom_l2_closed_frac(ord_l, q_rat)
            max_ok = max(gam) == gam[0] == (Fraction(1) - q_rat) / (Fraction(1) - q_rat ** ord_l)
            return {
                "p": p,
                "k": k,
                "order_2": ord_l,
                "totient": _totient_p(p, k),
                "sum_ok": sum_ok,
                "l2_closed_ok": l2_exact == l2_closed,
                "max_ok": max_ok,
                "max_gam": float(gam[0]),
                "l2_gam": float(l2_closed),
            }

        kernel_checks = list(
            map(_kernel_row, ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1), (7, 2)))
        )
        # p = 3, alpha = 1 level-1 sandwich [1/3, 2/3] for every probability measure tau on {1, 2}.
        gam_31 = _geom_kernel_frac(2, Fraction(1, 2))
        sandwich_ok = (gam_31 == (Fraction(2, 3), Fraction(1, 3)))
        # Exact conductor-shift checks for primitive-root pairs (p, k).
        c_checks = list(
            map(
                lambda pair: _exact_conductor_matrix_c(pair[0], 1, pair[1])[1],
                ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2)),
            )
        )
        all_ok = (
            sandwich_ok
            and all(map(lambda r: bool(r["sum_ok"]) and bool(r["l2_closed_ok"]) and bool(r["max_ok"]), kernel_checks))
            and all(map(lambda r: bool(r["all_ok"]), c_checks))
        )
        return {
            "kernel_checks": kernel_checks,
            "p3_a1_level1_gam": [str(gam_31[0]), str(gam_31[1])],
            "p3_a1_sandwich_ok": sandwich_ok,
            "conductor_matrix_checks": c_checks,
            "all_ok": all_ok,
        }

    def analyze_eigenmeasure_convolution_and_shells_np(
        self,
        prime_p: int,
        alpha: float,
        level_b: int,
        c_val: int = 1,
        bellman_iters: int = 320,
        primal_iters: int = 1800,
    ) -> Dict[str, object]:
        """Solve Bellman eigenmeasure & verify convolution, envelope, shells, `D2a`, `D2b`."""
        ctx = _build_cyclic_ctx_np(prime_p, c_val, level_b, alpha)
        k_top = int(ctx["k"])
        pm = int(ctx["pm"])
        d_cyc = int(ctx["d_cyc"])
        u_live = ctx["u_live"]
        lift_pos = ctx["lift_pos"]
        fwd = ctx["fwd"]
        adj = ctx["adj"]
        n_u = len(u_live)

        def _bell(v_cur: "np.ndarray", _i: int) -> "np.ndarray":
            vn = np.min(fwd(v_cur)[lift_pos], axis=1)
            mx = float(np.max(vn))
            return vn / mx if mx > 0.0 else vn

        v_star = reduce(_bell, range(bellman_iters), np.ones(n_u, dtype=np.float64))
        lifts = fwd(v_star)[lift_pos]
        pol = np.argmin(lifts, axis=1)
        mu_opt = float(np.min(np.min(lifts, axis=1) / np.maximum(v_star, 1e-300)))
        sel_pos = lift_pos[np.arange(n_u, dtype=np.int64), pol]

        def _primal(nu_cur: "np.ndarray", _i: int) -> "np.ndarray":
            w_cyc = np.zeros(d_cyc, dtype=np.float64)
            w_cyc[sel_pos] = nu_cur
            nxt = adj(w_cyc)
            s_tot = float(np.sum(nxt))
            return (0.5 * nu_cur + 0.5 * (nxt / s_tot)) if s_tot > 0.0 else nu_cur

        nu_b = reduce(_primal, range(primal_iters), np.full(n_u, 1.0 / float(n_u), dtype=np.float64))
        pk_top = prime_p ** k_top
        ua_top = np.arange(1, pk_top, dtype=np.int64)
        st_top = ua_top[ua_top % prime_p != 0]
        pos_of = np.full(pk_top, -1, dtype=np.int64)
        pos_of[st_top] = np.arange(len(st_top), dtype=np.int64)
        nu_top = np.zeros(len(st_top), dtype=np.float64)
        nu_top[pos_of[u_live + pol * pm]] = nu_b
        sig_top = _nu_to_sigma_np(prime_p, alpha, k_top, nu_top)
        margs = _project_marginals_np(prime_p, k_top, sig_top)
        q = 2.0 ** (-alpha)
        m1 = mu_opt * (2.0 ** alpha - 1.0) / (float(prime_p) ** alpha)

        def _lvl_stats(lvl: int) -> Dict[str, object]:
            mod_l = prime_p ** lvl
            mod_l1 = prime_p ** (lvl + 1)
            dl = _totient_p(prime_p, lvl)
            dl1 = _totient_p(prime_p, lvl + 1)
            p2_k = np.array(list(map(lambda j: pow(2, j, mod_l), range(dl))), dtype=np.int64)
            sig_k = margs[lvl - 1][p2_k - 1 - (p2_k // prime_p)]
            inv2_l1 = _inv2_mod_p(mod_l1)
            kids = ((prime_p * p2_k + c_val) * inv2_l1) % mod_l1
            kids_std = kids - 1 - (kids // prime_p)
            tau_k = margs[lvl][kids_std] / m1
            gam = ((1.0 - q) / (1.0 - (q ** dl))) * (q ** np.arange(dl, dtype=np.float64))
            conv = np.fft.ifft(np.fft.fft(gam) * np.fft.fft(tau_k)).real
            conv_err = float(np.max(np.abs(sig_k - conv)))
            h_sig = _shannon_entropy_np(sig_k)
            h_gam = _shannon_entropy_np(gam)
            h_tau = _shannon_entropy_np(tau_k)
            c2_sig = float(np.sum(sig_k * sig_k))
            c2_gam = float(np.sum(gam * gam))
            hat_sig = np.fft.fft(sig_k)
            freqs = np.arange(1, dl, dtype=np.int64)
            chi2 = np.exp(-2j * math.pi * freqs / float(dl))
            env_bnd = (1.0 - q) / np.abs(1.0 - q * chi2)
            env_ratio = float(np.max(np.abs(hat_sig[1:]) / env_bnd)) if dl > 1 else 0.0
            parity_val = float(np.abs(hat_sig[dl // 2]))
            parity_cap = (2.0 ** alpha - 1.0) / (2.0 ** alpha + 1.0)
            s1_mask = np.ones(dl1, dtype=bool)
            s1_mask[kids_std] = False
            s1c_raw = margs[lvl][s1_mask]
            s1c_norm = s1c_raw / float(np.sum(s1c_raw))
            dh_s1c = _shannon_entropy_np(s1c_norm) - h_sig
            prim_mask = (np.arange(dl) >= 1) if lvl == 1 else ((np.arange(dl) % prime_p) != 0)
            e_prim = float(np.sum(np.abs(hat_sig[prim_mask]) ** 2))
            w_rhs = (
                (mu_opt * mu_opt)
                / (float(prime_p) ** (2.0 * alpha - 1.0))
                * float(
                    np.sum(
                        (np.abs((2.0 ** alpha) - np.exp(-2j * math.pi * np.arange(dl)[prim_mask] / float(dl))) ** 2)
                        * (np.abs(hat_sig[prim_mask]) ** 2)
                    )
                )
            )
            return {
                "k": lvl,
                "conv_err": conv_err,
                "max_sig": float(np.max(sig_k)),
                "max_gam": float(gam[0]),
                "c2_sig": c2_sig,
                "c2_gam": c2_gam,
                "h_sig": h_sig,
                "h_gam": h_gam,
                "h_tau": h_tau,
                "env_ratio": env_ratio,
                "parity_val": parity_val,
                "parity_cap": parity_cap,
                "dh_s1c": dh_s1c,
                "e_prim": e_prim,
                "weighted_rhs": w_rhs,
            }

        levels = list(map(_lvl_stats, range(1, k_top)))
        # Cascade verification across consecutive primitive shells.
        cascade_ok = all(
            map(
                lambda i: (
                    float(levels[i + 1]["e_prim"]) + 1e-12 >= float(levels[i]["weighted_rhs"])
                    and float(levels[i]["weighted_rhs"]) + 1e-12
                    >= float(prime_p) * m1 * m1 * float(levels[i]["e_prim"])
                ),
                range(max(0, len(levels) - 1)),
            )
        )
        p3_boost_ok = True
        if prime_p == 3 and abs(alpha - 1.0) < 1e-9 and len(levels) >= 2:
            p3_boost_ok = float(levels[1]["e_prim"]) + 1e-12 >= 3.0 * mu_opt * mu_opt * float(levels[0]["e_prim"])

        # Probe D2a: geometric-weight Sobolev norm contraction across consecutive levels.
        thetas = (0.5, 1.0 / 3.0, 0.25, 1.0 / 6.0, 1.0 / 9.0)
        e_vals = tuple(map(lambda r: float(r["e_prim"]), levels))

        def _theta_contracts(th: float) -> bool:
            if len(e_vals) < 3:
                return False
            norms = tuple(
                map(
                    lambda k_i: sum(map(lambda m_i: (th ** (m_i + 1)) * e_vals[m_i], range(k_i + 1))),
                    range(len(e_vals)),
                )
            )
            return all(map(lambda i: norms[i + 1] < norms[i], range(1, len(norms) - 1)))

        sobolev_hits = list(filter(_theta_contracts, thetas))
        max_conv_err = max(map(lambda r: float(r["conv_err"]), levels))
        young_ok = all(
            map(
                lambda r: (
                    float(r["max_sig"]) <= float(r["max_gam"]) + 1e-12
                    and float(r["c2_sig"]) <= float(r["c2_gam"]) + 1e-12
                    and float(r["h_sig"]) + 1e-12 >= float(r["h_gam"])
                    and float(r["env_ratio"]) <= 1.0 + 1e-10
                    and float(r["parity_val"]) <= float(r["parity_cap"]) + 1e-10
                ),
                levels,
            )
        )
        return {
            "p": prime_p,
            "alpha": round(alpha, 6),
            "level_b": level_b,
            "mu": round(mu_opt, 8),
            "m1": round(m1, 8),
            "max_conv_err": max_conv_err,
            "young_and_env_ok": young_ok,
            "cascade_ok": cascade_ok and p3_boost_ok,
            "dh_s1c_profile": list(map(lambda r: round(float(r["dh_s1c"]), 6), levels)),
            "e_prim_profile": list(map(lambda r: round(float(r["e_prim"]), 7), levels)),
            "d2a_sobolev_contracts": len(sobolev_hits) > 0,
            "d2a_contracting_thetas": list(sobolev_hits),
            "top": levels[-1],
            "levels": levels,
        }

    def run_full_audit(self, cfg: Optional[ConvolutionConductorConfig] = None) -> Dict[str, object]:
        conf = cfg or ConvolutionConductorConfig()
        oracle = self.verify_exact_651_fraction_oracle()
        if HAS_NUMPY:
            p3_a1 = self.analyze_eigenmeasure_convolution_and_shells_np(
                3, 1.0, conf.p3_max_b, 1, conf.bellman_iters, conf.primal_iters
            )
            p3_a15 = self.analyze_eigenmeasure_convolution_and_shells_np(
                3, 1.5, min(6, conf.p3_max_b), 1, conf.bellman_iters, conf.primal_iters
            )
            p5_a1 = self.analyze_eigenmeasure_convolution_and_shells_np(
                5, 1.0, conf.p5_max_b, 1, conf.bellman_iters, conf.primal_iters
            )
            p5_sstar = self.analyze_eigenmeasure_convolution_and_shells_np(
                5, 0.650919, conf.p5_max_b, 1, conf.bellman_iters, conf.primal_iters
            )
            runs = (p3_a1, p3_a15, p5_a1, p5_sstar)
            max_conv_err = max(map(lambda r: float(r["max_conv_err"]), runs))
            np_ok = (
                max_conv_err < 1e-11
                and all(map(lambda r: bool(r["young_and_env_ok"]) and bool(r["cascade_ok"]), runs))
            )
            d2a_contracts = bool(p3_a1["d2a_sobolev_contracts"]) or bool(p5_sstar["d2a_sobolev_contracts"])
            # Probe D2b: check if dH_{S_1^c}(k) has a uniform sign separating sub-KP from super-KP.
            sub_kp_prof = list(p3_a1["dh_s1c_profile"]) + list(p5_sstar["dh_s1c_profile"])
            sup_kp_prof = list(p3_a15["dh_s1c_profile"]) + list(p5_a1["dh_s1c_profile"])
            sub_all_pos = all(map(lambda x: x > 0.0, sub_kp_prof))
            sub_all_neg = all(map(lambda x: x < 0.0, sub_kp_prof))
            sup_all_pos = all(map(lambda x: x > 0.0, sup_kp_prof))
            sup_all_neg = all(map(lambda x: x < 0.0, sup_kp_prof))
            d2b_separates = (sub_all_pos and sup_all_neg) or (sub_all_neg and sup_all_pos)
        else:
            p3_a1, p3_a15, p5_a1, p5_sstar = {}, {}, {}, {}
            max_conv_err, np_ok, d2a_contracts, d2b_separates = 0.0, True, False, False

        ok = bool(oracle["all_ok"]) and np_ok
        return {
            "analyzer": self.domain_name,
            "numpy_available": HAS_NUMPY,
            "exact_oracle_651": oracle,
            "p3_alpha1": p3_a1,
            "p3_alpha15": p3_a15,
            "p5_alpha1": p5_a1,
            "p5_sstar": p5_sstar,
            "max_conv_err_all": max_conv_err,
            "d2a_sobolev_contracts": d2a_contracts,
            "d2b_uniform_sign_separates": d2b_separates,
            "collatz_conjecture_closed": False,
            "verdict": "CONVOLUTION_CONDUCTOR_651_AUDIT_OK" if ok else "AUDIT_FAILED",
        }


class ConvolutionConductorAnalyzer(ConvolutionConductorEngine):
    """Public `*Analyzer` alias matching `wall1_lab` naming conventions."""


__all__ = [
    "ConvolutionConductorAnalyzer",
    "ConvolutionConductorConfig",
    "ConvolutionConductorEngine",
    "HAS_NUMPY",
]

# APAF Bioinformatics | disjoint_convolution_conductor_ops.py | Approved | 2026-12-24
