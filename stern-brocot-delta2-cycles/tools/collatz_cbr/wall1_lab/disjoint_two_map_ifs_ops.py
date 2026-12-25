"""Two-Map Forward-Collatz Profinite Transfer & Primitive-Root Microscope (#647).

Strictly zero-loop, Python 3.9.6-safe, HAS_NUMPY-guarded OOP analyzer backing
`KrasikovTwoMapWordBridgeAndPrimitiveRootCore` (`#647`).
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import product
import math
from typing import Dict, List, Optional, Sequence, Tuple

try:
    import numpy as np  # type: ignore

    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore
    HAS_NUMPY = False

from .disjoint_bellman_spectral_ops import (
    BellmanSpectralConfig,
    BellmanSpectralEngine,
)
from .domain_base import BaseDomainAnalyzer


def _coprime_mod_p_pow(p: int, k: int) -> Tuple[int, ...]:
    mod_pk = p ** k
    return tuple(filter(lambda u: u % p != 0, range(1, mod_pk)))


def _totient_p_pow(p: int, k: int) -> int:
    return (p - 1) * (p ** (k - 1)) if k >= 1 else 1


def _inv2_mod(mod_n: int) -> int:
    return (mod_n + 1) // 2


def _div2_pow_mod(p: int, k: int, j: int, u: int) -> int:
    mod_pk = p ** k
    return (u * pow(_inv2_mod(mod_pk), j, mod_pk)) % mod_pk


def _mul2_pow_mod(p: int, k: int, j: int, r: int) -> int:
    mod_pk = p ** k
    return (pow(2, j, mod_pk) * r) % mod_pk


def _odd_child_mod(p: int, c: int, k: int, u: int) -> int:
    mod_pk = p ** k
    return ((p * u + c) * _inv2_mod(mod_pk)) % mod_pk


def _mult_order(base: int, mod_n: int) -> int:
    def _step(state: Tuple[int, int, bool], step_i: int) -> Tuple[int, int, bool]:
        cur, found, done = state
        if done:
            return state
        nxt = (cur * base) % mod_n
        if nxt == 1:
            return (nxt, step_i, True)
        return (nxt, found, False)

    _, order, _ = reduce(_step, range(1, mod_n + 1), (1, 0, False))
    return order


def _word_ones(word: Tuple[bool, ...]) -> int:
    return sum(map(lambda b: 1 if b else 0, word))


def _word_affine_c(p: int, c: int, word: Tuple[bool, ...]) -> int:
    def _step(acc: Tuple[int, int], bit: bool) -> Tuple[int, int]:
        val, length = acc
        if bit:
            return (p * val + c * (1 << length), length + 1)
        return (val, length + 1)

    total, _ = reduce(_step, reversed(word), (0, 0))
    return total


def _exact_word_shell(p: int, c: int, word: Tuple[bool, ...], r: int) -> bool:
    m = _word_ones(word)
    diff = (1 << len(word)) * r - _word_affine_c(p, c, word)
    return (diff % (p ** m) == 0) and (diff % (p ** (m + 1)) != 0)


def _exact_kl_matrix_row(p: int, c: int, k: int, s_exp: int, u: int) -> Dict[int, Fraction]:
    """Exact rational `K_{k -> k-1}(r, u)` entries for integer `s_exp >= 1`."""
    d_phi = _totient_p_pow(p, k)
    q = Fraction(1, 1 << s_exp)
    inv_geom = Fraction(1, 1) / (Fraction(1, 1) - (q ** d_phi))
    p_over_2_s = Fraction(p, 2) ** s_exp
    child = _odd_child_mod(p, c, k, u)

    def _accum(acc: Dict[int, Fraction], j: int) -> Dict[int, Fraction]:
        r = _div2_pow_mod(p, k, j, child)
        nxt = dict(acc)
        nxt[r] = nxt.get(r, Fraction(0)) + inv_geom * (q ** j) * p_over_2_s
        return nxt

    return reduce(_accum, range(d_phi), {})


def _float_two_map_step_vec(
    p: int, c: int, alpha: float, mu: float, k: int, f_prev: Tuple[float, ...]
) -> Tuple[float, ...]:
    mod_prev = p ** (k - 1)
    states_prev = _coprime_mod_p_pow(p, k - 1)
    idx_prev = dict(zip(states_prev, range(len(states_prev))))
    states_cur = _coprime_mod_p_pow(p, k)
    w0 = 2.0 ** (-alpha)
    w1 = ((float(p) / 2.0) ** alpha) / mu
    inv_p_map: Dict[int, float] = dict(
        map(
            lambda u: (_odd_child_mod(p, c, k, u), f_prev[idx_prev[u]]),
            states_prev,
        )
    )

    def _eval(r: int) -> float:
        r0 = (2 * r) % mod_prev
        return w0 * f_prev[idx_prev[r0]] + w1 * inv_p_map.get(r, 0.0)

    return tuple(map(_eval, states_cur))


def _float_two_map_step_np(
    p: int, c: int, alpha: float, mu: float, k: int, f_prev: "np.ndarray"
) -> "np.ndarray":
    mod_prev = p ** (k - 1)
    mod_cur = p ** k
    u_all = np.arange(1, mod_cur, dtype=np.int64)
    states_cur = u_all[u_all % p != 0]
    p_all = np.arange(1, mod_prev, dtype=np.int64)
    states_prev = p_all[p_all % p != 0]
    # Compact index lookup via direct formula: index of r in coprimeModP(p, k) is r - 1 - r // p.
    prev_idx = (2 * states_cur) % mod_prev
    prev_pos = prev_idx - 1 - (prev_idx // p)
    out = (2.0 ** (-alpha)) * f_prev[prev_pos]
    children = ((p * states_prev + c) * _inv2_mod(mod_cur)) % mod_cur
    child_pos = children - 1 - (children // p)
    w1 = ((float(p) / 2.0) ** alpha) / mu
    out[child_pos] = out[child_pos] + w1 * f_prev
    return out


def _float_nu_to_sigma_np(
    p: int, alpha: float, k: int, nu: "np.ndarray"
) -> "np.ndarray":
    mod_k = p ** k
    d_phi = _totient_p_pow(p, k)
    u_all = np.arange(1, mod_k, dtype=np.int64)
    states_k = u_all[u_all % p != 0]
    inv2 = _inv2_mod(mod_k)
    q = 2.0 ** (-alpha)
    # Fast exact O(D * |R_k|) cyclic resolvent using successive doubling by 2.
    def _step(acc: Tuple["np.ndarray", "np.ndarray", float], _: int) -> Tuple["np.ndarray", "np.ndarray", float]:
        total, cur_u, cur_w = acc
        pos = cur_u - 1 - (cur_u // p)
        return (total + cur_w * nu[pos], (cur_u * inv2) % mod_k, cur_w * q)

    total_vec, _, _ = reduce(
        _step,
        range(d_phi),
        (np.zeros_like(nu, dtype=np.float64), states_k.copy(), 1.0),
    )
    return ((1.0 - q) / (1.0 - (q ** d_phi))) * total_vec


def _power_iter_primal_sigma_np(
    p: int, c: int, alpha: float, max_b: int, n_iters: int
) -> Dict[str, object]:
    """Compute near-optimal primal `nu_B` and transformed `sigma_B` on `R_{1+B}` via dual-subgradient/Bellman."""
    bell_eng = BellmanSpectralEngine()
    b_res = bell_eng.solve_level_np(p, c, max_b, alpha, iters=n_iters)
    k = 1 + max_b
    mod_k = p ** k
    d_phi = _totient_p_pow(p, k)
    u_all = np.arange(1, mod_k, dtype=np.int64)
    states_k = u_all[u_all % p != 0]
    n_states = len(states_k)
    # Build primal sub-eigenmeasure nu_{1+B} by projecting optimal adversary policy stationary distribution.
    lam = (float(p) ** (alpha - 1.0)) / ((2.0 ** alpha) - 1.0)
    rho_nl = float(b_res.rho_nl_lower)
    mu = max(1e-12, rho_nl * lam)
    def _bell_all(acc: np.ndarray, lv: int) -> np.ndarray:
        step_k = 1 + lv
        mod_step = p ** step_k
        mod_prev = p ** (step_k - 1)
        u_s = np.arange(1, mod_step, dtype=np.int64)
        st = u_s[u_s % p != 0]
        inv2 = _inv2_mod(mod_step)
        d_s = _totient_p_pow(p, step_k)
        q = 2.0 ** (-alpha)
        p_s = (float(p) / 2.0) ** alpha
        u_p = np.arange(1, mod_prev, dtype=np.int64)
        st_p = u_p[u_p % p != 0]
        child_tbl = np.zeros(mod_step, dtype=np.float64)
        ch = ((p * st_p + c) * inv2) % mod_step
        child_tbl[ch] = acc
        vals = np.zeros(len(st), dtype=np.float64)

        def _cyc(st_acc: Tuple[np.ndarray, np.ndarray, float], _: int) -> Tuple[np.ndarray, np.ndarray, float]:
            tot, cur_r, wt = st_acc
            return (tot + wt * child_tbl[cur_r], (2 * cur_r) % mod_step, wt * q)

        tot_v, _, _ = reduce(_cyc, range(d_s), (vals, st.copy(), 1.0))
        return (p_s / (1.0 - (q ** d_s))) * tot_v

    n_prev = _totient_p_pow(p, k - 1)

    def _bell_norm(cur: np.ndarray, _: int) -> np.ndarray:
        nxt = _bell_all(cur, max_b).reshape((p, n_prev)).min(axis=0)
        return nxt / max(1e-30, float(nxt.mean()))

    h_prev = reduce(_bell_norm, range(min(60, n_iters)), np.ones(n_prev, dtype=np.float64))
    h_b = _bell_all(h_prev, max_b)
    # Build stationary distribution nu_B via mirror-descent / softmin over lifts of the top-level operator.
    mod_prev = p ** (k - 1)
    u_p = np.arange(1, mod_prev, dtype=np.int64)
    st_p = u_p[u_p % p != 0]
    inv2 = _inv2_mod(mod_k)
    q = 2.0 ** (-alpha)
    p_s = (float(p) / 2.0) ** alpha
    child_pos_p = (((p * st_p + c) * inv2) % mod_k)
    child_pos_p = child_pos_p - 1 - (child_pos_p // p)

    # Approximate optimal primal measure nu_B via multiplicative-weights (exponential gradient) on K_k.
    def _mw_step(nu_cur: np.ndarray, step_i: int) -> np.ndarray:
        # Compute K^T nu_cur on R_{k-1}
        sig_cur = _float_nu_to_sigma_np(p, alpha, k, nu_cur)
        rhs_p = (p_s / (1.0 - q)) * sig_cur[child_pos_p]
        nu_p = nu_cur.reshape((p, len(st_p))).sum(axis=0)
        ratio = np.where(nu_p > 1e-18, rhs_p / np.maximum(nu_p, 1e-18), 1.0)
        # Push mass down where K^T nu > mu nu, and re-weight lifts to match policy.
        lift_mat = nu_cur.reshape((p, len(st_p)))
        # Choose lift that minimises h_b, mixed slightly with current nu.
        eta = 0.25 / math.sqrt(step_i + 1.0)
        col_mul = np.exp(-eta * np.clip(ratio - float(np.median(ratio)), -5.0, 5.0))
        nxt = lift_mat * col_mul[np.newaxis, :]
        # Smooth toward minimising lift inside h_b.
        h_mat = h_b.reshape((p, len(st_p)))
        min_j = h_mat.argmin(axis=0)
        one_hot = np.zeros_like(lift_mat)
        one_hot[min_j, np.arange(len(st_p))] = 1.0
        col_sums = nxt.sum(axis=0, keepdims=True)
        blended = (1.0 - 0.15 * eta) * nxt + (0.15 * eta) * (col_sums * one_hot)
        s = float(blended.sum())
        return blended.reshape(-1) / max(1e-30, s)

    nu0 = np.full(n_states, 1.0 / float(n_states), dtype=np.float64)
    nu_b = reduce(_mw_step, range(48), nu0)
    sig_b = _float_nu_to_sigma_np(p, alpha, k, nu_b)
    # Verify exact cycle-ordered Fourier transform (generator = 2 mod p^k).
    gen_seq = reduce(
        lambda acc, _: (acc[0] + (acc[1],), (2 * acc[1]) % mod_k),
        range(d_phi - 1),
        ((), 1),
    )
    cyc_order = gen_seq[0] + (gen_seq[1],)
    cyc_pos = np.array(cyc_order, dtype=np.int64)
    cyc_pos = cyc_pos - 1 - (cyc_pos // p)
    sig_cyc = sig_b[cyc_pos]
    fft_vals = np.abs(np.fft.rfft(sig_cyc))
    # Normalised by DC component (chi = 1).
    dc = max(1e-30, float(fft_vals[0]))
    norm_fft = fft_vals / dc
    nontriv = norm_fft[1:] if len(norm_fft) > 1 else np.array([0.0])
    top_idx = int(np.argmax(nontriv)) + 1 if len(nontriv) > 0 else 0
    # Theoretical T_0 spectral gap |1 - 2^{-alpha} chi(2)^{-1}| / (1 - 2^{-alpha}) at top_idx.
    ang = 2.0 * math.pi * float(top_idx) / float(d_phi)
    gap_top = abs(1.0 - (2.0 ** (-alpha)) * cmath.exp(-1j * ang)) / (1.0 - 2.0 ** (-alpha))
    # Cocycle ratio min_{u} sigma(2u) / (2^{-alpha} sigma(u)).
    shifted_sig = np.roll(sig_cyc, -1)
    cocycle_ratio = float(np.min(shifted_sig / np.maximum((2.0 ** (-alpha)) * sig_cyc, 1e-30)))
    # Renyi spectrum tau_B(theta) = log sum sigma^theta / log(p^B) for theta in [0.5, 1, 2, 4].
    log_pb = math.log(float(p ** max_b))
    renyi = dict(
        map(
            lambda th: (
                f"theta_{th}",
                round(math.log(max(1e-300, float(np.sum(np.power(np.maximum(sig_b, 1e-300), th))))) / log_pb, 6),
            ),
            (0.5, 1.0, 2.0, 4.0),
        )
    )
    shannon = -float(np.sum(sig_b * np.log(np.maximum(sig_b, 1e-300)))) / math.log(float(n_states))
    return {
        "prime_p": p,
        "level_b": max_b,
        "n_states": n_states,
        "rho_nl_lower": round(rho_nl, 6),
        "mu_est": round(mu, 6),
        "sigma_sum": round(float(sig_b.sum()), 12),
        "sigma_min": round(float(sig_b.min()), 8),
        "sigma_max": round(float(sig_b.max()), 8),
        "sigma_shannon_rate": round(shannon, 6),
        "renyi_tau": renyi,
        "max_nontrivial_char_ratio": round(float(nontriv.max()), 6),
        "mean_nontrivial_char_ratio": round(float(nontriv.mean()), 6),
        "top_char_freq": top_idx,
        "top_char_t0_gap_mult": round(gap_top, 6),
        "min_x2_cocycle_ratio": round(cocycle_ratio, 6),
        "cocycle_ge_one_ok": cocycle_ratio >= 1.0 - 1e-9,
    }


@dataclass(frozen=True)
class TwoMapIFSConfig:
    """Configuration for `TwoMapCollatzIFSAnalyzer`."""

    max_word_n: int = 12
    bellman_p3_max_b: int = 6
    bellman_p5_max_b: int = 4
    bellman_iters: int = 200
    char_p3_b: int = 5
    char_p5_b: int = 3


class TwoMapCollatzIFSAnalyzer(BaseDomainAnalyzer):
    """Exact oracle & spectral microscope for Lean `#647`."""

    @property
    def domain_name(self) -> str:
        return "two_map_collatz_ifs_647"

    def __init__(self) -> None:
        self.name = "two_map_collatz_ifs_647"

    def verify_bijection_and_word_oracle(self) -> Dict[str, object]:
        """Exact `Fraction` checks for `nu <-> sigma`, word expansion, and primitive-root iff."""
        # 1. Bijection & two-map transfer identity for p=3, c in {1, -1, 5}, k=1..2, s=1.
        def _check_bij(p: int, c: int, k: int, s_exp: int) -> Dict[str, object]:
            states_k = _coprime_mod_p_pow(p, k)
            states_k1 = _coprime_mod_p_pow(p, k + 1)
            q = Fraction(1, 1 << s_exp)
            d_k = _totient_p_pow(p, k)
            d_k1 = _totient_p_pow(p, k + 1)
            # Use uniform projective probability measure nu_k = 1 / |R_k|.
            nu_k = dict(map(lambda u: (u, Fraction(1, len(states_k))), states_k))
            nu_k1 = dict(map(lambda r: (r, Fraction(1, len(states_k1))), states_k1))

            def _to_sig(st: Tuple[int, ...], kk: int, d_phi: int, nu: Dict[int, Fraction]) -> Dict[int, Fraction]:
                fac = (Fraction(1, 1) - q) / (Fraction(1, 1) - (q ** d_phi))
                return dict(
                    map(
                        lambda u: (
                            u,
                            fac
                            * sum(
                                map(lambda j: (q ** j) * nu[_div2_pow_mod(p, kk, j, u)], range(d_phi)),
                                Fraction(0),
                            ),
                        ),
                        st,
                    )
                )

            sig_k = _to_sig(states_k, k, d_k, nu_k)
            sig_k1 = _to_sig(states_k1, k + 1, d_k1, nu_k1)
            sum_ok = sum(sig_k.values(), Fraction(0)) == Fraction(1, 1)
            proj_ok = all(
                map(
                    lambda u: sum(
                        map(
                            lambda r: sig_k1[r],
                            filter(lambda r: r % (p ** k) == u, states_k1),
                        ),
                        Fraction(0),
                    )
                    == sig_k[u],
                    states_k,
                )
            )
            inv_ok = all(
                map(
                    lambda u: (sig_k[u] - q * sig_k[_div2_pow_mod(p, k, 1, u)]) / (Fraction(1, 1) - q)
                    == nu_k[u],
                    states_k,
                )
            )
            p_over_2_s = Fraction(p, 2) ** s_exp
            adj_ok = all(
                map(
                    lambda u: p_over_2_s * sig_k1[_odd_child_mod(p, c, k + 1, u)]
                    == (Fraction(1, 1) - q)
                    * sum(
                        map(lambda rv: nu_k1[rv[0]] * rv[1], _exact_kl_matrix_row(p, c, k + 1, s_exp, u).items()),
                        Fraction(0),
                    ),
                    states_k,
                )
            )
            return {"p": p, "c": c, "k": k, "sum_ok": sum_ok, "proj_ok": proj_ok, "inv_ok": inv_ok, "adj_ok": adj_ok}

        bij_rows = (
            _check_bij(3, 1, 1, 1),
            _check_bij(3, -1, 1, 1),
            _check_bij(3, 5, 1, 1),
            _check_bij(3, 1, 2, 1),
            _check_bij(5, 1, 1, 1),
        )

        # 2. Exact n-step binary parity-word identity for (p, c, n) in {(3, 1, 4), (3, -1, 3), (5, 1, 3)}.
        def _check_word(p: int, c: int, n: int, s_exp: int, mu: Fraction) -> Dict[str, object]:
            q = Fraction(1, 1 << s_exp)
            w1 = (Fraction(p, 1) ** s_exp) / mu
            w_pair = (q, q * w1)
            all_words = tuple(product((False, True), repeat=n))

            def _iter_fn(acc: Dict[int, Fraction], step_i: int) -> Dict[int, Fraction]:
                kk = 1 + step_i + 1
                mod_prev = p ** (kk - 1)
                st_prev = _coprime_mod_p_pow(p, kk - 1)
                st_cur = _coprime_mod_p_pow(p, kk)
                inv_p = dict(map(lambda u: (_odd_child_mod(p, c, kk, u), acc[u]), st_prev))
                return dict(
                    map(
                        lambda r: (r, w_pair[0] * acc[(2 * r) % mod_prev] + w_pair[1] * inv_p.get(r, Fraction(0))),
                        st_cur,
                    )
                )

            op_vals = reduce(
                _iter_fn,
                range(n),
                dict(map(lambda u: (u, Fraction(1, 1)), _coprime_mod_p_pow(p, 1))),
            )
            states_top = _coprime_mod_p_pow(p, 1 + n)
            word_vals = dict(
                map(
                    lambda r: (
                        r,
                        sum(
                            map(
                                lambda w: (q ** n) * (w1 ** _word_ones(w))
                                if _exact_word_shell(p, c, w, r)
                                else Fraction(0),
                                all_words,
                            ),
                            Fraction(0),
                        ),
                    ),
                    states_top,
                )
            )
            ok = all(map(lambda r: op_vals[r] == word_vals[r], states_top))
            return {"p": p, "c": c, "n": n, "word_eq_ok": ok, "n_states": len(states_top)}

        word_rows = (
            _check_word(3, 1, 4, 1, Fraction(1, 1)),
            _check_word(3, -1, 3, 1, Fraction(1, 1)),
            _check_word(5, 1, 3, 1, Fraction(1, 1)),
        )

        # 3. Primitive-root / non-Wieferich dichotomy on p in {3, 5, 7, 11, 13, 17, 23, 31}.
        def _check_prime(p: int) -> Dict[str, object]:
            ord_p = _mult_order(2, p)
            ord_p2 = _mult_order(2, p * p)
            non_wief = pow(2, p - 1, p * p) != 1
            states_2 = _coprime_mod_p_pow(p, 2)
            # Check exact condition: every r in R_2 has some j < phi(p^2) with 2^{j+1} r == 1 (mod p) and != 1 (mod p^2).
            d2 = _totient_p_pow(p, 2)
            all_live = all(
                map(
                    lambda r: any(
                        map(
                            lambda t: (pow(2, t, p) * r) % p == 1 and (pow(2, t, p * p) * r) % (p * p) != 1,
                            range(1, d2 + 1),
                        )
                    ),
                    states_2,
                )
            )
            pred = ord_p2 == p * (p - 1)
            return {
                "prime_p": p, "ord_p": ord_p, "ord_p2": ord_p2, "non_wieferich": non_wief,
                "all_r2_live": all_live, "iff_ok": (all_live == pred) and (pred == ((ord_p == p - 1) and non_wief)),
            }

        prime_rows = tuple(map(_check_prime, (3, 5, 7, 11, 13, 17, 23, 31)))
        return {
            "bijection_rows": bij_rows,
            "all_bijection_ok": all(map(lambda r: r["sum_ok"] and r["proj_ok"] and r["inv_ok"] and r["adj_ok"], bij_rows)),
            "word_rows": word_rows,
            "all_word_ok": all(map(lambda r: r["word_eq_ok"], word_rows)),
            "prime_rows": prime_rows,
            "all_prime_iff_ok": all(map(lambda r: r["iff_ok"], prime_rows)),
        }

    @staticmethod
    def _bell_row(p: int, b: int, res: object) -> Dict[str, object]:
        rho = float(getattr(res, "rho_nl_lower"))
        return {"prime_p": p, "level_b": b, "rho_nl": round(rho, 6), "b_times_gap": round(float(b) * (1.0 - rho), 6)}

    def run_p3_vs_p5_bellman_s1(self, p3_max_b: int, p5_max_b: int, iters: int) -> Dict[str, object]:
        """Decisive `p = 3` vs. `p = 5` Bellman sweep at `s = 1.0` (`lam_p(1) = 1`)."""
        if not HAS_NUMPY:
            return {"numpy_required": True, "p3_s1_rows": (), "p5_s1_rows": ()}
        eng = BellmanSpectralEngine()
        p3_rows = tuple(map(lambda b: self._bell_row(3, b, eng.solve_level_np(3, 1, b, 1.0, iters=iters)), range(1, p3_max_b + 1)))
        p5_rows = tuple(map(lambda b: self._bell_row(5, b, eng.solve_level_np(5, 1, b, 1.0, iters=iters)), range(1, p5_max_b + 1)))
        return {"p3_s1_rows": p3_rows, "p5_s1_rows": p5_rows}

    def run_lp_free_iter_sweep(self, max_n: int) -> Dict[str, object]:
        """LP-free `min_r (L_{1, alpha}^n 1)(r)` sweep across `alpha in {0.81, 0.84, 0.85, 0.90, 1.00}`."""
        alphas = (0.81, 0.84, 0.85, 0.90, 1.00)

        def _sweep_alpha(alpha: float) -> Dict[str, object]:
            if HAS_NUMPY:
                init = np.ones(_totient_p_pow(3, 1), dtype=np.float64)

                def _step_np(state: Tuple["np.ndarray", Tuple[Dict[str, object], ...]], step_i: int) -> Tuple["np.ndarray", Tuple[Dict[str, object], ...]]:
                    n = step_i + 1
                    nxt = _float_two_map_step_np(3, 1, alpha, 1.0, 1 + n, state[0])
                    min_i = int(np.argmin(nxt))
                    # Recover actual residue r via r - 1 - r // 3 == min_i -> 3*(min_i // 2) + (1 + min_i % 2).
                    r_min = 3 * (min_i // 2) + (1 + (min_i % 2))
                    row = {
                        "n": n,
                        "min_val": round(float(nxt[min_i]), 6),
                        "mean_val": round(float(nxt.mean()), 6),
                        "max_val": round(float(nxt.max()), 6),
                        "r_min": r_min,
                    }
                    return (nxt, state[1] + (row,))

                _, rows = reduce(_step_np, range(max_n), (init, ()))
            else:
                init_py = tuple(1.0 for _ in _coprime_mod_p_pow(3, 1))

                def _step_py(state: Tuple[Tuple[float, ...], Tuple[Dict[str, object], ...]], step_i: int) -> Tuple[Tuple[float, ...], Tuple[Dict[str, object], ...]]:
                    n = step_i + 1
                    nxt = _float_two_map_step_vec(3, 1, alpha, 1.0, 1 + n, state[0])
                    st = _coprime_mod_p_pow(3, 1 + n)
                    min_v = min(nxt)
                    min_i = nxt.index(min_v)
                    row = {
                        "n": n,
                        "min_val": round(min_v, 6),
                        "mean_val": round(sum(nxt) / float(len(nxt)), 6),
                        "max_val": round(max(nxt), 6),
                        "r_min": st[min_i],
                    }
                    return (nxt, state[1] + (row,))

                _, rows = reduce(_step_py, range(max_n), (init_py, ()))
            crossed = tuple(filter(lambda r: float(r["min_val"]) > 1.0, rows))
            first_cross = int(crossed[0]["n"]) if crossed else None
            # Parity-word weight breakdown for alpha=0.84 or n<=8 at final r_min.
            last_r = int(rows[-1]["r_min"])
            n_wd = min(8, max_n)
            r_wd = last_r % (3 ** (1 + n_wd))
            all_w = tuple(product((False, True), repeat=n_wd))
            w_hits = tuple(filter(lambda w: _exact_word_shell(3, 1, w, r_wd), all_w))
            mean_ones_frac = (
                sum(map(_word_ones, w_hits), 0) / float(max(1, len(w_hits) * n_wd))
                if w_hits
                else 0.0
            )
            return {
                "alpha": alpha,
                "first_cross_gt_one_n": first_cross,
                "rows": rows,
                "r_min_word_probe_n": n_wd,
                "r_min_word_probe_r": r_wd,
                "r_min_word_hit_count": len(w_hits),
                "r_min_mean_ones_frac": round(mean_ones_frac, 4),
            }

        return {"sweeps": tuple(map(_sweep_alpha, alphas))}

    def run_full_audit(self, cfg: Optional[TwoMapIFSConfig] = None) -> Dict[str, object]:
        c = cfg or TwoMapIFSConfig()
        oracle = self.verify_bijection_and_word_oracle()
        p3_vs_p5 = self.run_p3_vs_p5_bellman_s1(
            c.bellman_p3_max_b, c.bellman_p5_max_b, c.bellman_iters
        )
        lp_free = self.run_lp_free_iter_sweep(c.max_word_n)
        char_p3: Optional[Dict[str, object]] = None
        char_p5: Optional[Dict[str, object]] = None
        if HAS_NUMPY:
            char_p3 = _power_iter_primal_sigma_np(3, 1, 1.0, c.char_p3_b, c.bellman_iters)
            char_p5 = _power_iter_primal_sigma_np(5, 1, 1.0, c.char_p5_b, c.bellman_iters)
        all_ok = (
            bool(oracle["all_bijection_ok"])
            and bool(oracle["all_word_ok"])
            and bool(oracle["all_prime_iff_ok"])
        )
        return {
            "analyzer": self.name,
            "numpy_available": HAS_NUMPY,
            "exact_oracle_647": oracle,
            "p3_vs_p5_s1": p3_vs_p5,
            "lp_free_iter_sweep": lp_free,
            "dirichlet_char_p3_s1": char_p3,
            "dirichlet_char_p5_s1": char_p5,
            "collatz_conjecture_closed": False,
            "verdict": "TWO_MAP_IFS_AUDIT_OK" if all_ok else "TWO_MAP_IFS_AUDIT_FAILED",
        }


__all__ = [
    "HAS_NUMPY",
    "TwoMapCollatzIFSAnalyzer",
    "TwoMapIFSConfig",
]

# APAF Bioinformatics | disjoint_two_map_ifs_ops.py | Approved | 2026-12-24
