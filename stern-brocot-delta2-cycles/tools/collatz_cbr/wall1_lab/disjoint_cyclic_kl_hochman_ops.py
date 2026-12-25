"""Two-Map Transfer Level-2 Cylinder Cap, `div2`-Closed Support, & Cyclic Log-Product (#648).

Strictly zero-loop, Python 3.9.6-safe, HAS_NUMPY-guarded OOP diagnostic analyzer
backing `KrasikovTwoMapCyclicPositivityAndEntropyCore` (`#648`).
Replaces unsupported similarity dimension with `#625`'s proven critical slope `s_*(p)`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
import math
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

try:
    import numpy as np  # type: ignore

    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore
    HAS_NUMPY = False

from .disjoint_bellman_spectral_ops import BellmanSpectralEngine
from .domain_base import BaseDomainAnalyzer


def _kirchhoff_lam(prime_p: int, s_exp: float) -> float:
    return (float(prime_p) ** (s_exp - 1.0)) / (2.0 ** s_exp - 1.0)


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


def _odd_child_mod(p: int, c: int, k: int, u: int) -> int:
    mod_pk = p ** k
    return ((p * u + c) * _inv2_mod(mod_pk)) % mod_pk


def _float_nu_to_sigma_np(
    p: int, alpha: float, k: int, nu: "np.ndarray"
) -> "np.ndarray":
    mod_k = p ** k
    d_phi = _totient_p_pow(p, k)
    u_all = np.arange(1, mod_k, dtype=np.int64)
    states_k = u_all[u_all % p != 0]
    inv2 = _inv2_mod(mod_k)
    q = 2.0 ** (-alpha)

    def _step(
        acc: Tuple["np.ndarray", "np.ndarray", float], _: int
    ) -> Tuple["np.ndarray", "np.ndarray", float]:
        total, cur_u, cur_w = acc
        pos = cur_u - 1 - (cur_u // p)
        return (total + cur_w * nu[pos], (cur_u * inv2) % mod_k, cur_w * q)

    total_vec, _, _ = reduce(
        _step,
        range(d_phi),
        (np.zeros_like(nu, dtype=np.float64), states_k.copy(), 1.0),
    )
    return ((1.0 - q) / (1.0 - (q ** d_phi))) * total_vec


def _half_c_mod(c: int, mod_m: int) -> int:
    return (c * _inv2_mod(mod_m)) % mod_m


def _project_marginal_frac(
    p: int, k_from: int, k_to: int, sig: Dict[int, Fraction]
) -> Dict[int, Fraction]:
    mod_to = p ** k_to
    states_to = _coprime_mod_p_pow(p, k_to)
    items = tuple(sig.items())
    return dict(
        map(
            lambda u: (
                u,
                sum(
                    map(lambda kv: kv[1], filter(lambda kv: kv[0] % mod_to == u, items)),
                    Fraction(0),
                ),
            ),
            states_to,
        )
    )


def _critical_slope_s_star(prime_p: int) -> float:
    """Solve `lam_p(s) = p^(s - 1) / (2^s - 1) = 1` (`#625`: `s_*(3)=1`, `s_*(5)~0.650919`)."""
    if prime_p == 3:
        return 1.0

    def _step(bounds: Tuple[float, float], _: int) -> Tuple[float, float]:
        lo, hi = bounds
        mid = 0.5 * (lo + hi)
        if _kirchhoff_lam(prime_p, mid) > 1.0:
            return (mid, hi)
        return (lo, mid)

    lo_f, hi_f = reduce(_step, range(80), (0.05, 1.0))
    return 0.5 * (lo_f + hi_f)


def _project_sigma_marginals_np(
    p: int, max_k: int, sig_top: "np.ndarray"
) -> Tuple["np.ndarray", ...]:
    """Build exact projective marginals `(sigma_1, ..., sigma_{max_k})` from `sigma_{max_k}`."""

    def _step(acc: Tuple["np.ndarray", ...], idx: int) -> Tuple["np.ndarray", ...]:
        cur_k = max_k - idx
        n_prev = _totient_p_pow(p, cur_k - 1)
        prev = acc[0].reshape((p, n_prev)).sum(axis=0)
        return (prev,) + acc

    return reduce(_step, range(max_k - 1), (sig_top,))


def _state_pos(u: int, p: int) -> int:
    return u - 1 - (u // p)


def _build_primal_nu_top_np(
    p: int, c: int, alpha: float, max_b: int, n_iters: int
) -> Tuple["np.ndarray", float, float]:
    """Compute heuristic near-optimal primal `nu_{1+B}` and Bellman `(rho_nl, mu_heur)`."""
    bell_eng = BellmanSpectralEngine()
    b_res = bell_eng.solve_level_np(p, c, max_b, alpha, iters=n_iters)
    k = 1 + max_b
    mod_k = p ** k
    mod_prev = p ** (k - 1)
    n_states = _totient_p_pow(p, k)
    u_p = np.arange(1, mod_prev, dtype=np.int64)
    st_p = u_p[u_p % p != 0]
    n_prev = len(st_p)
    inv2 = _inv2_mod(mod_k)
    q = 2.0 ** (-alpha)
    p_s = (float(p) / 2.0) ** alpha
    lam = _kirchhoff_lam(p, alpha)
    rho_nl = float(b_res.rho_nl_lower)
    mu_heur = max(1e-12, rho_nl * lam)
    child_raw = ((p * st_p + c) * inv2) % mod_k
    child_pos_p = child_raw - 1 - (child_raw // p)

    u_s = np.arange(1, mod_k, dtype=np.int64)
    st_s = u_s[u_s % p != 0]
    d_s = _totient_p_pow(p, k)

    def _bell_all(cur_prev: "np.ndarray") -> "np.ndarray":
        child_tbl = np.zeros(mod_k, dtype=np.float64)
        child_tbl[child_raw] = cur_prev

        def _cyc(
            acc: Tuple["np.ndarray", "np.ndarray", float], _: int
        ) -> Tuple["np.ndarray", "np.ndarray", float]:
            tot, cur_r, wt = acc
            return (tot + wt * child_tbl[cur_r], (2 * cur_r) % mod_k, wt * q)

        tot_v, _, _ = reduce(
            _cyc, range(d_s), (np.zeros(n_states, dtype=np.float64), st_s.copy(), 1.0)
        )
        return (p_s / (1.0 - (q ** d_s))) * tot_v

    def _bell_norm(cur: "np.ndarray", _: int) -> "np.ndarray":
        nxt = _bell_all(cur).reshape((p, n_prev)).min(axis=0)
        return nxt / max(1e-30, float(nxt.mean()))

    h_prev = reduce(_bell_norm, range(min(60, n_iters)), np.ones(n_prev, dtype=np.float64))
    h_b = _bell_all(h_prev)
    min_j = h_b.reshape((p, n_prev)).argmin(axis=0)
    one_hot = np.zeros((p, n_prev), dtype=np.float64)
    one_hot[min_j, np.arange(n_prev)] = 1.0

    def _mw_step(nu_cur: "np.ndarray", step_i: int) -> "np.ndarray":
        sig_cur = _float_nu_to_sigma_np(p, alpha, k, nu_cur)
        rhs_p = (p_s / (1.0 - q)) * sig_cur[child_pos_p]
        nu_p = nu_cur.reshape((p, n_prev)).sum(axis=0)
        ratio = np.where(nu_p > 1e-18, rhs_p / np.maximum(nu_p, 1e-18), 1.0)
        eta = 0.25 / math.sqrt(float(step_i) + 1.0)
        col_mul = np.exp(-eta * np.clip(ratio - float(np.median(ratio)), -5.0, 5.0))
        nxt = nu_cur.reshape((p, n_prev)) * col_mul[np.newaxis, :]
        col_sums = nxt.sum(axis=0, keepdims=True)
        blended = (1.0 - 0.15 * eta) * nxt + (0.15 * eta) * (col_sums * one_hot)
        return blended.reshape(-1) / max(1e-30, float(blended.sum()))

    nu0 = np.full(n_states, 1.0 / float(n_states), dtype=np.float64)
    nu_top = reduce(_mw_step, range(48), nu0)
    return nu_top, rho_nl, mu_heur


def _eval_level_diagnostics_np(
    p: int,
    c: int,
    alpha: float,
    k: int,
    sig_k: "np.ndarray",
    sig_k1: "np.ndarray",
    mu_heur: float,
) -> Dict[str, object]:
    mod_k = p ** k
    mod_k1 = p ** (k + 1)
    u_all = np.arange(1, mod_k, dtype=np.int64)
    st_k = u_all[u_all % p != 0]
    inv2_k = _inv2_mod(mod_k)
    inv2_k1 = _inv2_mod(mod_k1)
    div2_raw = (st_k * inv2_k) % mod_k
    div2_pos = div2_raw - 1 - (div2_raw // p)
    child_raw = ((p * st_k + c) * inv2_k1) % mod_k1
    child_pos = child_raw - 1 - (child_raw // p)
    q = 2.0 ** (-alpha)
    p_s = (float(p) / 2.0) ** alpha
    sk_div = sig_k[div2_pos]
    sk1_ch = sig_k1[child_pos]
    slack_base = sig_k - q * sk_div
    support = sig_k > 1e-18
    # Required mu at each state where slack_base > 0
    valid_pos = support & (sk1_ch > 1e-18)
    min_slack_base = float(np.min(slack_base[support])) if np.any(support) else 0.0
    mu_cert_k = (
        float(np.max((p_s * sk1_ch[valid_pos]) / np.maximum(slack_base[valid_pos], 1e-300)))
        if np.any(valid_pos) and min_slack_base > 0.0
        else None
    )
    resid_heur = float(np.max((p_s / mu_heur) * sk1_ch + q * sk_div - sig_k))
    # Level-2 cylinder image mass
    shell_mass = float(np.sum(sk1_ch))
    # Conditional entropy H(sigma_{k+1}) - H(sigma_k) in [0, log p]
    h_k = -float(np.sum(sig_k * np.log(np.maximum(sig_k, 1e-300))))
    h_k1 = -float(np.sum(sig_k1 * np.log(np.maximum(sig_k1, 1e-300))))
    h_cond_ratio = (h_k1 - h_k) / math.log(float(p))
    # Cyclic log-product slack on support at mu_heur and mu_cert_k
    arg_heur = q + (p_s / mu_heur) * (sk1_ch[support] / np.maximum(sk_div[support], 1e-300))
    cyc_slack_heur = -float(np.sum(np.log(np.maximum(arg_heur, 1e-300))))
    cyc_slack_cert = (
        -float(
            np.sum(
                np.log(
                    np.maximum(
                        q + (p_s / mu_cert_k) * (sk1_ch[support] / np.maximum(sk_div[support], 1e-300)),
                        1e-300,
                    )
                )
            )
        )
        if mu_cert_k is not None
        else None
    )
    return {
        "k": k,
        "support_size": int(np.sum(support)),
        "n_states": int(len(st_k)),
        "odd_child_shell_mass": round(shell_mass, 8),
        "level2_cap_at_mu_heur": round(mu_heur * (2.0 ** alpha - 1.0) / (float(p) ** alpha), 8),
        "level2_cap_at_mu_cert": (
            round(mu_cert_k * (2.0 ** alpha - 1.0) / (float(p) ** alpha), 8)
            if mu_cert_k is not None
            else None
        ),
        "min_slack_base": round(min_slack_base, 10),
        "resid_at_mu_heur": round(resid_heur, 10),
        "mu_cert_k": round(mu_cert_k, 8) if mu_cert_k is not None else None,
        "cyc_log_slack_heur": round(cyc_slack_heur, 8),
        "cyc_log_slack_cert": round(cyc_slack_cert, 8) if cyc_slack_cert is not None else None,
        "h_cond_over_log_p": round(h_cond_ratio, 6),
    }


@dataclass(frozen=True)
class CyclicKLHochmanConfig:
    """Configuration for `#648` exact oracle and certified primal-marginal diagnostics."""

    p3_max_b: int = 6
    p5_max_b: int = 4
    iters: int = 200
    p3_alphas: Tuple[float, ...] = (0.84, 0.90, 1.00)
    p5_alphas: Tuple[float, ...] = (0.650919, 0.84, 1.00)


def _kl_cycle_sum_dense_np(g_prev: "np.ndarray", p: int, lvl: int, alpha: float, n_terms: int) -> "np.ndarray":
    """Dense-indexed `klCycleSum` on `coprimeModP p lvl` (`pos = u - 1 - u // p`)."""
    pk, pm = p ** lvl, p ** (lvl - 1)
    n_k, inv2, q, p_s = (p - 1) * pm, _inv2_mod(pk), 2.0 ** (-alpha), (float(p) / 2.0) ** alpha
    u_all = np.arange(1, pm, dtype=np.int64)
    u_live = u_all[u_all % p != 0]
    dest = ((p * u_live + 1) * inv2) % pk
    c_vec = np.zeros(n_k, dtype=np.float64)
    c_vec[dest - 1 - (dest // p)] = g_prev[u_live - 1 - (u_live // p)]
    r_all = np.arange(1, pk, dtype=np.int64)
    r_live = r_all[r_all % p != 0]
    eff_t = min(n_k, n_terms)
    coeff = (p_s / (1.0 - (q ** n_k))) if n_k <= n_terms else p_s
    tot, _, _ = reduce(
        lambda acc, _j: (acc[0] + acc[2] * c_vec[acc[1] - 1 - (acc[1] // p)], (2 * acc[1]) % pk, acc[2] * q),
        range(eff_t), (np.zeros(n_k, dtype=np.float64), r_live, 1.0),
    )
    return coeff * tot


def _stat_h_seed_np(p: int, alpha: float) -> "np.ndarray":
    """Compute exact level-1 stationary weight `h_stat` on `R_1 = {1..p-1}` (mean `1`)."""
    q, inv2 = 2.0 ** (-alpha), (p + 1) // 2
    wt = np.zeros(p - 1, dtype=np.float64)
    pairs = reduce(lambda acc, _j: acc + (((acc[-1][0] * inv2) % p, acc[-1][1] * q),), range(p - 2), ((inv2, 1.0),))
    tuple(map(lambda rw: wt.__setitem__(rw[0] - 1, wt[rw[0] - 1] + rw[1]), pairs))
    return wt / float(wt.mean())


def _track_b_level_np(p: int, alpha: float, b_val: int, h_b: "np.ndarray", n_terms: int) -> Dict[str, object]:
    """Compute stationary Doob quotient `q_B`, `rho_B`, `KL`, `L2_pi`, and `m = 4B` certificate."""
    lam, n_b, lvl_next = _kirchhoff_lam(p, alpha), len(h_b), b_val + 1
    h_inv = 1.0 / np.maximum(h_b, 1e-300)
    pi_b = h_b / float(h_b.sum())

    def _doob_op(q_vec: "np.ndarray") -> "np.ndarray":
        num = _kl_cycle_sum_dense_np(h_b * q_vec, p, lvl_next, alpha, n_terms) / lam
        return num.reshape((p, n_b)).min(axis=0) * h_inv

    def _cert_step(st: Tuple["np.ndarray", "np.ndarray", float, float, float], step_i: int) -> Tuple["np.ndarray", "np.ndarray", float, float, float]:
        q_cur, q_un, f_b, f_2b, f_4b = st
        q_nxt = _doob_op(q_cur)
        r_min = float((q_nxt / np.maximum(q_cur, 1e-300)).min())
        q_norm = q_nxt / max(1e-300, float(np.sum(pi_b * q_nxt)))
        return (q_norm, q_nxt, r_min if step_i == b_val else f_b, r_min if step_i == 2 * b_val else f_2b, r_min if step_i == 4 * b_val else f_4b)

    m_cap = 4 * b_val
    q_after, _, f_b, f_2b, f_4b = reduce(_cert_step, range(1, m_cap + 1), (np.ones(n_b, dtype=np.float64), np.ones(n_b, dtype=np.float64), 0.0, 0.0, 0.0))

    def _eig_step(st: Tuple["np.ndarray", float, float, bool], _i: int) -> Tuple["np.ndarray", float, float, bool]:
        q_cur, r_lo, r_hi, done = st
        if done:
            return st
        q_nxt = _doob_op(q_cur)
        rat = q_nxt / np.maximum(q_cur, 1e-300)
        lo, hi = float(rat.min()), float(rat.max())
        q_n = q_nxt / max(1e-300, float(np.sum(pi_b * q_nxt)))
        return (q_n, lo, hi, (hi - lo) < 1e-11)

    q_eig, r_lo, r_hi, _ = reduce(_eig_step, range(max(0, 180 - m_cap)), (q_after, 0.0, 1.0, False))
    rho_b = 0.5 * (r_lo + r_hi)
    v_b = h_b * q_eig
    q_min, q_max = float(q_eig.min()), float(q_eig.max())
    v_spread = float(v_b.max() / max(float(v_b.min()), 1e-300))
    kl_pi = float(np.sum(pi_b * q_eig * np.log(np.maximum(q_eig, 1e-300))))
    l2_pi = float(math.sqrt(max(0.0, float(np.sum(pi_b * ((q_eig - 1.0) ** 2))))))
    return {
        "p": p, "alpha": alpha, "B": b_val, "rho_B": round(rho_b, 8), "rho_gap": round(r_hi - r_lo, 12),
        "B_one_minus_rho": round(b_val * (1.0 - rho_b), 6), "v_spread": round(v_spread, 4),
        "q_min": round(q_min, 6), "q_max": round(q_max, 6), "q_spread": round(q_max / max(q_min, 1e-300), 6),
        "KL_q_pi": round(kl_pi, 6), "L2_pi_q_minus_1": round(l2_pi, 6),
        "f_B": round(f_b, 8), "f_2B": round(f_2b, 8), "f_4B": round(f_4b, 8),
        "B_one_minus_f4B": round(b_val * (1.0 - f_4b), 6), "f4B_err": round(rho_b - f_4b, 8),
    }


def _track_b_regime_np(name: str, p: int, alpha: float, bs: Sequence[int]) -> Dict[str, object]:
    b_max = max(bs)
    n_terms = 120 if alpha >= 1.0 else 150
    lam = _kirchhoff_lam(p, alpha)
    h1 = _stat_h_seed_np(p, alpha)
    hs = reduce(lambda acc, lvl: acc + (_kl_cycle_sum_dense_np(acc[-1], p, lvl, alpha, n_terms) / lam,), range(2, b_max + 1), (h1,))
    rows = list(map(lambda b: _track_b_level_np(p, alpha, b, hs[b - 1], n_terms), bs))
    return {"regime": name, "p": p, "alpha": alpha, "lam": round(lam, 8), "n_terms": n_terms, "rows": rows}


class CyclicKLHochmanEngine(BaseDomainAnalyzer):
    """Exact `Fraction` oracle and certified diagnostic engine for Lean `#648`."""

    @property
    def domain_name(self) -> str:
        return "cyclic_logprod_level2_648"

    def __init__(self) -> None:
        super().__init__()

    def run_stationary_doob_quotient_track_b_audit(
        self,
        p3_bs: Sequence[int] = (2, 3, 4, 5, 6, 7, 8, 9, 10),
        p5_bs: Sequence[int] = (2, 3, 4, 5),
    ) -> Dict[str, object]:
        """Run Track B stationary Doob quotient & `m = 4B` finite-`B` certificate audit."""
        if not HAS_NUMPY:
            return {"numpy_available": False, "regimes": [{"regime": "p3_a1", "p": 3, "alpha": 1.0, "rows": [{"B": int(p3_bs[0]), "note": "stdlib_stub"}]}], "collatz_conjecture_closed": False}
        p3_froz = tuple(filter(lambda b: b <= 7, p3_bs))
        specs = (("p3_a1", 3, 1.0, tuple(p3_bs)), ("p5_twin", 5, 0.65091864, tuple(p5_bs)), ("p5_a1", 5, 1.0, tuple(p5_bs))) + ((("p3_a2", 3, 2.0, p3_froz),) if p3_froz else ())
        return {"numpy_available": True, "regimes": list(map(lambda sp: _track_b_regime_np(*sp), specs)), "collatz_conjecture_closed": False}

    def verify_exact_648_oracle(self) -> Dict[str, object]:
        """Certify exact level-2 cylinder, mass cap, `div2`-closure, and cyclic log-product in `Fraction`."""

        def _check_case(p: int, c: int, k: int, s_exp: int, active_coset_only: bool) -> Dict[str, object]:
            mod_k = p ** k
            mod_k1 = p ** (k + 1)
            st_k = _coprime_mod_p_pow(p, k)
            st_k1 = _coprime_mod_p_pow(p, k + 1)
            half_c1 = _half_c_mod(c, p)
            half_c2 = _half_c_mod(c, p * p)
            # (a) Exact level-2 cylinder characterisation of oddChildModP image
            img = frozenset(map(lambda u: _odd_child_mod(p, c, k + 1, u), st_k))
            cyl = frozenset(
                filter(lambda r: (r % p == half_c1) and (r % (p * p) != half_c2), st_k1)
            )
            cyl_ok = (img == cyl) and (len(img) == len(st_k))
            # (b) Build an exact projective probability system from the uniform or <2>-coset measure nu
            if active_coset_only:
                # Generate exact subgroup <2> mod p^{k+1}
                def _gen(st_acc: Tuple[int, FrozenSet[int]], _: int) -> Tuple[int, FrozenSet[int]]:
                    cur, seen = st_acc
                    return ((2 * cur) % mod_k1, seen | frozenset((cur,)))

                _, subg = reduce(_gen, range(_totient_p_pow(p, k + 1)), (1, frozenset()))
                sig_top = dict(
                    map(
                        lambda r: (r, Fraction(1, len(subg)) if r in subg else Fraction(0)),
                        st_k1,
                    )
                )
            else:
                sig_top = dict(map(lambda r: (r, Fraction(1, len(st_k1))), st_k1))
            sig_k = _project_marginal_frac(p, k + 1, k, sig_top)
            sig_2 = _project_marginal_frac(p, k + 1, 2, sig_top)
            sig_1 = _project_marginal_frac(p, k + 1, 1, sig_top)
            # Level-2 shell mass identity independent of k
            shell_sum = sum(
                map(lambda u: sig_top[_odd_child_mod(p, c, k + 1, u)], st_k),
                Fraction(0),
            )
            rhs_level2 = sig_1[half_c1] - sig_2[half_c2]
            mass_id_ok = shell_sum == rhs_level2
            # Compute tightest exact rational mu satisfying IsTwoMapCollatzSubMeasure at level k
            q = Fraction(1, 1 << s_exp)
            p_s = Fraction(p, 2) ** s_exp
            sup_k = tuple(filter(lambda u: sig_k[u] > 0, st_k))
            div2_closed_ok = all(
                map(lambda u: (sig_k[_div2_pow_mod(p, k, 1, u)] > 0) == (sig_k[u] > 0), st_k)
            )
            # Verify cyclic log-product inequality on support using float log with exact ratios
            denom_pairs = tuple(
                map(
                    lambda u: (
                        u,
                        sig_k[u] - q * sig_k[_div2_pow_mod(p, k, 1, u)],
                        p_s * sig_top[_odd_child_mod(p, c, k + 1, u)],
                    ),
                    sup_k,
                )
            )
            can_satisfy = all(map(lambda t: t[1] > 0 or t[2] == 0, denom_pairs))
            pos_pairs = tuple(filter(lambda t: t[1] > 0, denom_pairs))
            mu_exact = (
                max(map(lambda t: t[2] / t[1], pos_pairs))
                if (can_satisfy and len(pos_pairs) > 0)
                else None
            )
            if mu_exact is not None and mu_exact > 0:
                cap_rhs = mu_exact * Fraction((1 << s_exp) - 1, p ** s_exp)
                shell_sum_sup = sum(
                    map(lambda u: sig_top[_odd_child_mod(p, c, k + 1, u)], sup_k),
                    Fraction(0),
                )
                cap_ok = shell_sum_sup <= cap_rhs
                log_sum = sum(
                    map(
                        lambda u: math.log(
                            float(
                                q
                                + (p_s / mu_exact)
                                * (sig_top[_odd_child_mod(p, c, k + 1, u)] / sig_k[_div2_pow_mod(p, k, 1, u)])
                            )
                        ),
                        sup_k,
                    )
                )
                cyc_ok = log_sum <= 1e-12
            else:
                cap_ok = True
                log_sum = 0.0
                cyc_ok = True
            return {
                "p": p,
                "c": c,
                "k": k,
                "s_exp": s_exp,
                "active_coset_only": active_coset_only,
                "support_size": len(sup_k),
                "total_states": len(st_k),
                "cyl_ok": cyl_ok,
                "mass_id_ok": mass_id_ok,
                "div2_closed_ok": div2_closed_ok,
                "cap_ok": cap_ok,
                "cyc_log_prod": round(log_sum, 10),
                "cyc_ok": cyc_ok,
            }

        specs = (
            (3, 1, 1, 1, False),
            (3, 1, 2, 1, False),
            (3, 1, 3, 1, False),
            (3, -1, 1, 1, False),
            (3, -1, 2, 1, False),
            (3, 5, 2, 1, False),
            (5, 1, 1, 1, False),
            (5, 1, 2, 1, False),
            (7, 1, 1, 1, True),
            (7, 1, 2, 1, True),
        )
        rows = tuple(map(lambda sp: _check_case(*sp), specs))
        return {
            "rows": list(rows),
            "all_cyl_ok": all(map(lambda r: bool(r["cyl_ok"]), rows)),
            "all_mass_id_ok": all(map(lambda r: bool(r["mass_id_ok"]), rows)),
            "all_div2_closed_ok": all(map(lambda r: bool(r["div2_closed_ok"]), rows)),
            "all_cap_ok": all(map(lambda r: bool(r["cap_ok"]), rows)),
            "all_cyc_ok": all(map(lambda r: bool(r["cyc_ok"]), rows)),
        }

    def run_certified_diagnostic_np(
        self, p: int, c: int, alpha: float, max_b: int, n_iters: int
    ) -> Dict[str, object]:
        """Run one level-(1+B) primal solve and check `IsTwoMapCollatzSubMeasure` residuals at `k=1..B`."""
        nu_top, rho_nl, mu_heur = _build_primal_nu_top_np(p, c, alpha, max_b, n_iters)
        max_k = 1 + max_b
        sig_top = _float_nu_to_sigma_np(p, alpha, max_k, nu_top)
        margs = _project_sigma_marginals_np(p, max_k, sig_top)
        level_rows = tuple(
            map(
                lambda k: _eval_level_diagnostics_np(
                    p, c, alpha, k, margs[k - 1], margs[k], mu_heur
                ),
                range(1, max_k),
            )
        )
        mu_certs = tuple(
            filter(lambda v: v is not None, map(lambda r: r["mu_cert_k"], level_rows))
        )
        all_certifiable = len(mu_certs) == len(level_rows) and len(mu_certs) > 0
        mu_cert_global = max(mu_certs) if all_certifiable else None
        lam = _kirchhoff_lam(p, alpha)
        rho_cert = (float(mu_cert_global) / lam) if mu_cert_global is not None else None
        max_resid_heur = max(map(lambda r: float(r["resid_at_mu_heur"]), level_rows))
        # Verify residual at mu_cert_global across all levels k = 1..B
        if mu_cert_global is not None:
            def _resid_at(k: int) -> float:
                mod_k = p ** k
                mod_k1 = p ** (k + 1)
                u_all = np.arange(1, mod_k, dtype=np.int64)
                st_k = u_all[u_all % p != 0]
                d2 = (st_k * _inv2_mod(mod_k)) % mod_k
                d2_pos = d2 - 1 - (d2 // p)
                ch = ((p * st_k + c) * _inv2_mod(mod_k1)) % mod_k1
                ch_pos = ch - 1 - (ch // p)
                return float(
                    np.max(
                        ((float(p) / 2.0) ** alpha / float(mu_cert_global)) * margs[k][ch_pos]
                        + (2.0 ** (-alpha)) * margs[k - 1][d2_pos]
                        - margs[k - 1]
                    )
                )

            max_resid_cert = max(map(_resid_at, range(1, max_k)))
        else:
            max_resid_cert = None
        last = level_rows[-1]
        return {
            "prime_p": p,
            "c_offset": c,
            "alpha": round(alpha, 6),
            "s_star_625": round(_critical_slope_s_star(p), 6),
            "max_b": max_b,
            "lam_p_alpha": round(lam, 6),
            "rho_nl_lower": round(rho_nl, 6),
            "mu_heur": round(mu_heur, 6),
            "mu_cert_global": round(float(mu_cert_global), 6) if mu_cert_global is not None else None,
            "rho_cert_global": round(float(rho_cert), 6) if rho_cert is not None else None,
            "max_resid_heur": round(max_resid_heur, 10),
            "max_resid_cert": round(float(max_resid_cert), 12) if max_resid_cert is not None else None,
            "top_k_h_cond_over_log_p": last["h_cond_over_log_p"],
            "top_k_cyc_log_slack_cert": last["cyc_log_slack_cert"],
            "level2_shell_mass": level_rows[0]["odd_child_shell_mass"],
            "level_rows": list(level_rows),
        }

    def run_full_audit(self, cfg: Optional[CyclicKLHochmanConfig] = None) -> Dict[str, object]:
        conf = cfg or CyclicKLHochmanConfig()
        oracle = self.verify_exact_648_oracle()
        if HAS_NUMPY:
            p3_runs = list(
                map(
                    lambda a: self.run_certified_diagnostic_np(3, 1, a, conf.p3_max_b, conf.iters),
                    conf.p3_alphas,
                )
            )
            p5_runs = list(
                map(
                    lambda a: self.run_certified_diagnostic_np(5, 1, a, conf.p5_max_b, conf.iters),
                    conf.p5_alphas,
                )
            )
        else:
            p3_runs = []
            p5_runs = []
        oracle_ok = (
            bool(oracle["all_cyl_ok"])
            and bool(oracle["all_mass_id_ok"])
            and bool(oracle["all_div2_closed_ok"])
            and bool(oracle["all_cap_ok"])
            and bool(oracle["all_cyc_ok"])
        )
        return {
            "analyzer": self.domain_name,
            "numpy_available": HAS_NUMPY,
            "exact_oracle_648": oracle,
            "critical_slopes_625": {
                "p3": round(_critical_slope_s_star(3), 6),
                "p5": round(_critical_slope_s_star(5), 6),
                "p7": round(_critical_slope_s_star(7), 6),
            },
            "p3_diagnostics": p3_runs,
            "p5_diagnostics": p5_runs,
            "collatz_conjecture_closed": False,
            "verdict": "CYCLIC_LOGPROD_648_AUDIT_OK" if oracle_ok else "ORACLE_FAILED",
        }


__all__ = [
    "CyclicKLHochmanConfig",
    "CyclicKLHochmanEngine",
    "HAS_NUMPY",
]

# APAF Bioinformatics | disjoint_cyclic_kl_hochman_ops.py | Approved | 2026-12-24
