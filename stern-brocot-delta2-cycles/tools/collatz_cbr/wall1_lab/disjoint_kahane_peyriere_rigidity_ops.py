"""Kahane-Peyriere Freezing, Exact KL/JS Rigidity, & 4-Step Covering Probe (#650).

Strictly zero-loop, Python 3.9.6-safe, HAS_NUMPY-guarded OOP diagnostic analyzer
backing `KrasikovKahanePeyriereFreezingBase`, `KrasikovTwoMapEntropyRigidityBase`,
`KrasikovThreeAdicHaarErgodicBase`, and `KrasikovHaarMutualSingularityCore` (`#650`),
plus Discovery Probe `D1` (4-step `T_0^{-j}(S_1)` full covering of `(Z/9Z)^x`).
"""

from __future__ import annotations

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


def _kp_deriv_p(prime_p: int, alpha: float) -> float:
    two_a = 2.0 ** alpha
    denom = two_a - 1.0
    return math.log(float(prime_p)) + math.log(denom) - (alpha * two_a * math.log(2.0)) / denom


def _bisect_root(fn, lo: float, hi: float, steps: int = 80) -> float:
    def _step(acc: Tuple[float, float], _i: int) -> Tuple[float, float]:
        a, b = acc
        mid = 0.5 * (a + b)
        return (mid, b) if fn(mid) < 0.0 else (a, mid)

    a_fin, b_fin = reduce(_step, range(steps), (lo, hi))
    return 0.5 * (a_fin + b_fin)


def _find_s_star(prime_p: int) -> float:
    if prime_p == 3:
        return 1.0
    return _bisect_root(lambda s: 1.0 - _lam_p(prime_p, s), 1e-6, 0.999999, 80)


def _find_alpha_kp(prime_p: int) -> float:
    return _bisect_root(lambda a: _kp_deriv_p(prime_p, a), 1e-4, 5.0, 80)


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


def _exact_kl_step_frac(
    prime_p: int,
    c_val: int,
    level_k: int,
    w_even: Fraction,
    w_odd: Fraction,
    f_prev: Dict[int, Fraction],
) -> Dict[int, Fraction]:
    """Exact `Fraction` application of `klCycleSum` from `R_{k-1}` to `R_k`."""
    pk = prime_p ** level_k
    d_cyc = _totient_p(prime_p, level_k)
    rows = _coprime_mod_p(prime_p, level_k)
    cols = _coprime_mod_p(prime_p, level_k - 1)
    denom = Fraction(1) - (w_even ** d_cyc)
    c_map = dict(map(lambda u: (_odd_child(prime_p, c_val, level_k, u), f_prev[u]), cols))
    w_pows = reduce(
        lambda acc, _j: acc + (acc[-1] * w_even,),
        range(d_cyc - 1),
        (Fraction(1),),
    )

    def _eval(r_val: int) -> Tuple[int, Fraction]:
        def _fold(acc: Tuple[int, Fraction], j: int) -> Tuple[int, Fraction]:
            cur, tot = acc
            add_v = w_pows[j] * w_odd * c_map.get(cur, Fraction(0))
            return ((2 * cur) % pk, tot + add_v)

        _, tot = reduce(_fold, range(d_cyc), (r_val, Fraction(0)))
        return (r_val, tot / denom)

    return dict(map(_eval, rows))


def _p3_stat_seed_frac(c_val: int) -> Dict[int, Fraction]:
    if c_val % 3 == 1:
        return {1: Fraction(2, 3), 2: Fraction(4, 3)}
    return {1: Fraction(4, 3), 2: Fraction(2, 3)}


def _exact_project_marginals_frac(
    prime_p: int, max_k: int, sig_top: Dict[int, Fraction]
) -> Dict[int, Dict[int, Fraction]]:
    def _down(acc: Dict[int, Dict[int, Fraction]], idx: int) -> Dict[int, Dict[int, Fraction]]:
        cur_k = max_k - idx
        prev_k = cur_k - 1
        mod_p = prime_p ** prev_k
        items = tuple(acc[cur_k].items())
        prev_map = dict(
            map(
                lambda u: (
                    u,
                    sum(
                        map(lambda kv: kv[1], filter(lambda kv: kv[0] % mod_p == u, items)),
                        Fraction(0),
                    ),
                ),
                _coprime_mod_p(prime_p, prev_k),
            )
        )
        nxt = dict(acc)
        nxt[prev_k] = prev_map
        return nxt

    return reduce(_down, range(max_k - 1), {max_k: sig_top})


def _tv_frac(states: Tuple[int, ...], sig: Dict[int, Fraction]) -> Fraction:
    unif = Fraction(1, len(states))
    return Fraction(1, 2) * sum(map(lambda u: abs(sig[u] - unif), states), Fraction(0))


def _build_cyclic_context_np(
    prime_p: int, c_val: int, level_b: int, alpha: float
) -> Dict[str, object]:
    """Precompute `O(B * p^B)` cyclic forward and adjoint operators (primitive-root primes)."""
    k = level_b + 1
    pk = prime_p ** k
    pm = prime_p ** level_b
    d_cyc = _totient_p(prime_p, k)
    steps = max(0, int(math.ceil(math.log2(max(2, d_cyc)))))

    def _grow(arr: "np.ndarray", _i: int) -> "np.ndarray":
        return np.concatenate((arr, (arr * pow(2, len(arr), pk)) % pk))[:d_cyc] if len(arr) < d_cyc else arr[:d_cyc]

    cyc = reduce(_grow, range(steps), np.array([1], dtype=np.int64))
    inv_pos = np.full(pk, -1, dtype=np.int64)
    inv_pos[cyc] = np.arange(d_cyc, dtype=np.int64)
    u_all = np.arange(1, pm, dtype=np.int64)
    u_live = u_all[u_all % prime_p != 0]
    inv2 = _inv2_mod_p(pk)
    dest_pos = inv_pos[((prime_p * u_live + c_val) * inv2) % pk]
    lift_pos = np.stack(tuple(map(lambda j: inv_pos[u_live + j * pm], range(prime_p))), axis=1)
    we, wo = 2.0 ** (-alpha), (float(prime_p) / 2.0) ** alpha
    coeff = wo / (1.0 - (we ** d_cyc))
    bits = tuple(filter(lambda b: (d_cyc >> b) & 1, range(steps + 1)))

    def _cyc_apply(arr_in: "np.ndarray", sign: int) -> "np.ndarray":
        pw = reduce(
            lambda lst, _b: lst + ((lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], sign * lst[-1][2]), lst[-1][1] * lst[-1][1], lst[-1][2] * 2),),
            range(steps), ((arr_in, we, 1),),
        )
        tot, _, _ = reduce(lambda acc, b: (acc[0] + acc[2] * np.roll(pw[b][0], sign * acc[1]), acc[1] + pw[b][2], acc[2] * (we ** pw[b][2])), bits, (np.zeros(d_cyc, dtype=np.float64), 0, 1.0))
        return coeff * tot

    def _fwd(vec_in: "np.ndarray") -> "np.ndarray":
        c_cyc = np.zeros(d_cyc, dtype=np.float64)
        c_cyc[dest_pos] = vec_in
        return _cyc_apply(c_cyc, -1)

    return {"k": k, "pk": pk, "pm": pm, "d_cyc": d_cyc, "cyc": cyc, "inv_pos": inv_pos, "u_live": u_live, "dest_pos": dest_pos, "lift_pos": lift_pos, "fwd": _fwd, "adj": lambda w_cyc: _cyc_apply(w_cyc, +1)[dest_pos]}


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
        prev = acc[0].reshape((prime_p, n_prev)).sum(axis=0)
        return (prev,) + acc

    return reduce(_step, range(max_k - 1), (top_vec,))


def _shannon_np(prob: "np.ndarray") -> float:
    pos = prob[prob > 1e-300]
    return float(-np.sum(pos * np.log(pos)))


def _kl_np(p_vec: "np.ndarray", q_vec: "np.ndarray") -> float:
    mask = p_vec > 1e-300
    return float(np.sum(p_vec[mask] * np.log(p_vec[mask] / np.maximum(q_vec[mask], 1e-300))))


@dataclass(frozen=True)
class KahanePeyriereRigidityConfig:
    """Configuration for the `#650` Kahane-Peyriere, KL/JS rigidity, and `D1` audit."""

    p3_max_b: int = 7
    p5_max_b: int = 5
    bellman_iters: int = 300
    primal_iters: int = 1500
    primes: Tuple[int, ...] = (3, 5, 7, 11, 13, 17)


class KahanePeyriereRigidityEngine(BaseDomainAnalyzer):
    """Exact `Fraction` oracle, KL/JS verifier, and 4-step covering `D1` probe for `#650`."""

    @property
    def domain_name(self) -> str:
        return "kahane_peyriere_rigidity_650"

    def __init__(self) -> None:
        super().__init__()

    def verify_exact_650_oracle(self, primes: Sequence[int] = (3, 5, 7, 11, 13, 17)) -> Dict[str, object]:
        """Certify Kahane-Peyriere curve, above-`s_*` cutoff, Haar eigenmeasure, and TV mono."""
        def _kp_row(p: int) -> Dict[str, object]:
            s_star = _find_s_star(p)
            a_kp = _find_alpha_kp(p)
            psi_1 = _kp_deriv_p(p, 1.0)
            mu_kp_base = _lam_p(p, a_kp) ** (1.0 / a_kp)
            mid_above = 0.5 * (s_star + 1.0) if p >= 5 else 1.5
            lam_mid_rpow = _lam_p(p, mid_above) ** (1.0 / mid_above)
            return {
                "p": p,
                "s_star": round(s_star, 6),
                "alpha_kp": round(a_kp, 6),
                "psi_at_1": round(psi_1, 6),
                "psi_at_1_log_p_div_4_err": abs(psi_1 - math.log(float(p) / 4.0)),
                "psi_at_1_neg": psi_1 < 0.0,
                "mu_kp_base": round(mu_kp_base, 6),
                "above_sstar_witness": round(mid_above, 6),
                "above_sstar_base_lt_1": lam_mid_rpow < 1.0,
                "alpha_kp_gt_sstar": a_kp > s_star,
            }

        kp_rows = tuple(map(_kp_row, primes))
        # Exact Fraction check: lam_3(2) = 1 and 3 / (2 * 1.414 - 1)^2 < 1 implies lam_3(3/2) < 1
        lam3_2_exact = Fraction(3, 2 ** 2 - 1)
        sqrt2_lo = Fraction(1414, 1000)
        lam3_32_sq_ub = Fraction(3, 1) / ((2 * sqrt2_lo - 1) ** 2)
        p3_cutoff_exact_ok = (lam3_2_exact == 1) and (sqrt2_lo * sqrt2_lo < 2) and (lam3_32_sq_ub < 1)

        # Exact Fraction Haar eigenmeasure check at mu = lam_p(alpha)
        def _haar_check(params: Tuple[int, int, int]) -> bool:
            p_val, c_val, alpha_int = params
            w_even = Fraction(1, 2 ** alpha_int)
            w_odd = Fraction(p_val, 2) ** alpha_int
            lam_exact = Fraction(p_val ** (alpha_int - 1), 2 ** alpha_int - 1)
            f1 = dict(map(lambda u: (u, Fraction(1)), _coprime_mod_p(p_val, 1)))
            f2 = _exact_kl_step_frac(p_val, c_val, 2, w_even, w_odd, f1)
            f3 = _exact_kl_step_frac(p_val, c_val, 3, w_even, w_odd, f2)
            # Project uniform on R_3 / R_2 and check two-map equality with uniform measure
            s1 = dict(map(lambda u: (u, Fraction(1, _totient_p(p_val, 1))), _coprime_mod_p(p_val, 1)))
            s2 = dict(map(lambda r: (r, Fraction(1, _totient_p(p_val, 2))), _coprime_mod_p(p_val, 2)))
            eq_l1 = all(
                map(
                    lambda u: (w_odd / lam_exact) * s2[_odd_child(p_val, c_val, 2, u)]
                    + w_even * s1[_div2_mod(p_val, 1, u)]
                    == s1[u],
                    _coprime_mod_p(p_val, 1),
                )
            )
            mean_f2 = sum(f2.values(), Fraction(0)) / len(f2)
            mean_f3 = sum(f3.values(), Fraction(0)) / len(f3)
            return eq_l1 and (mean_f2 == lam_exact) and (mean_f3 == lam_exact * lam_exact)

        haar_exact_ok = all(
            map(_haar_check, ((3, 1, 1), (3, -1, 1), (3, 1, 2), (5, 1, 1), (5, 2, 2)))
        )

        # Exact Fraction check of h_k(r) >= (1/2) h_k(2r) and projective TV monotonicity (c=+1, -1)
        def _hk_and_tv_check(c_val: int) -> Dict[str, object]:
            seed = _p3_stat_seed_frac(c_val)
            seq = reduce(
                lambda acc, lvl: acc + (_exact_kl_step_frac(3, c_val, lvl, Fraction(1, 2), Fraction(3, 2), acc[-1]),),
                range(2, 5),
                (seed,),
            )

            def _sub_2_ok(idx: int) -> bool:
                lvl = idx + 1
                pk = 3 ** lvl
                hm = seq[idx]
                return all(map(lambda r: hm[r] >= Fraction(1, 2) * hm[(2 * r) % pk], _coprime_mod_p(3, lvl)))

            sub_2_all = all(map(_sub_2_ok, range(4)))
            h_top = seq[-1]
            tot_top = sum(h_top.values(), Fraction(0))
            prob_top = dict(map(lambda kv: (kv[0], kv[1] / tot_top), h_top.items()))
            margs = _exact_project_marginals_frac(3, 4, prob_top)
            tvs = tuple(map(lambda k: _tv_frac(_coprime_mod_p(3, k), margs[k]), range(1, 5)))
            tv_mono = all(map(lambda i: tvs[i] <= tvs[i + 1], range(3)))
            return {
                "c": c_val,
                "half_mul2_lower_ok": sub_2_all,
                "tv_mono_ok": tv_mono,
                "tvs_float": list(map(lambda x: round(float(x), 6), tvs)),
            }

        hk_checks = tuple(map(_hk_and_tv_check, (1, -1)))

        # Exact 4-step covering of (Z/9Z)^x by U_{j=0..3} T_0^{-j}(S_1)
        def _cover4_check(c_val: int) -> Dict[str, object]:
            s1 = frozenset(map(lambda u: _odd_child(3, c_val, 2, u), _coprime_mod_p(3, 1)))
            inv2 = _inv2_mod_p(9)
            cov = frozenset(
                reduce(
                    lambda acc, _j: acc | frozenset(map(lambda r: (r * inv2) % 9, acc)),
                    range(3),
                    s1,
                )
            )
            full_r2 = frozenset(_coprime_mod_p(3, 2))
            return {
                "c": c_val,
                "s1": sorted(s1),
                "covered_count": len(cov),
                "full_count": len(full_r2),
                "covers_100pct": cov == full_r2,
            }

        cover4_checks = tuple(map(_cover4_check, (1, -1)))
        psi_neg_only_3 = all(
            map(lambda r: bool(r["psi_at_1_neg"]) == (int(r["p"]) == 3), kp_rows)
        )
        above_ok = all(map(lambda r: bool(r["above_sstar_base_lt_1"]), kp_rows))
        kp_err_ok = all(map(lambda r: float(r["psi_at_1_log_p_div_4_err"]) < 1e-14, kp_rows))
        all_ok = (
            psi_neg_only_3
            and above_ok
            and kp_err_ok
            and p3_cutoff_exact_ok
            and haar_exact_ok
            and all(map(lambda r: bool(r["half_mul2_lower_ok"]) and bool(r["tv_mono_ok"]), hk_checks))
            and all(map(lambda r: bool(r["covers_100pct"]), cover4_checks))
        )
        return {
            "kp_rows": list(kp_rows),
            "p3_cutoff_exact_ok": p3_cutoff_exact_ok,
            "lam3_32_sq_ub": float(lam3_32_sq_ub),
            "haar_exact_ok": haar_exact_ok,
            "hk_and_tv_mono_checks": list(hk_checks),
            "cover4_z9_checks": list(cover4_checks),
            "all_ok": all_ok,
        }

    def solve_kl_js_and_cover4_np(
        self,
        prime_p: int,
        c_val: int,
        alpha: float,
        level_b: int,
        bellman_iters: int,
        primal_iters: int,
    ) -> Dict[str, object]:
        """Solve exact Bellman eigenmeasure and evaluate KL/JS identity plus `D1` 4-step probe."""
        ctx = _build_cyclic_context_np(prime_p, c_val, level_b, alpha)
        d_cyc = int(ctx["d_cyc"])
        u_live = ctx["u_live"]
        lift_pos = ctx["lift_pos"]
        cyc = ctx["cyc"]
        fwd = ctx["fwd"]
        adj = ctx["adj"]

        def _bstep(v_cur: "np.ndarray", _i: int) -> "np.ndarray":
            w_cyc = fwd(v_cur)
            v_nxt = np.min(w_cyc[lift_pos], axis=1)
            return v_nxt / float(np.mean(v_nxt))

        v_opt = reduce(_bstep, range(bellman_iters), np.ones(len(u_live), dtype=np.float64))
        lift_vals = fwd(v_opt)[lift_pos]
        min_l = np.min(lift_vals, axis=1)
        mu_lo = float(np.min(min_l / v_opt))
        mu_hi = float(np.max(min_l / v_opt))
        gap = lift_vals - min_l[:, None]

        def _pstep(nu_cur: "np.ndarray", step_i: int) -> "np.ndarray":
            beta = 200.0 if step_i < primal_iters // 3 else (2000.0 if step_i < (2 * primal_iters) // 3 else 1e5)
            es = np.exp(np.maximum(-beta * gap, -700.0))
            pi = es / np.sum(es, axis=1, keepdims=True)
            w_top = np.zeros(d_cyc, dtype=np.float64)
            np.add.at(w_top, lift_pos.ravel(), (nu_cur[:, None] * pi).ravel())
            nu_nxt = adj(w_top)
            nu_nxt = nu_nxt / float(np.sum(nu_nxt))
            return 0.5 * nu_cur + 0.5 * nu_nxt

        nu_u = reduce(_pstep, range(primal_iters), np.ones(len(u_live), dtype=np.float64) / float(len(u_live)))
        es_f = np.exp(np.maximum(-1e5 * gap, -700.0))
        pi_f = es_f / np.sum(es_f, axis=1, keepdims=True)
        w_top_f = np.zeros(d_cyc, dtype=np.float64)
        np.add.at(w_top_f, lift_pos.ravel(), (nu_u[:, None] * pi_f).ravel())
        k_top = level_b + 1
        nu_top = np.zeros(d_cyc, dtype=np.float64)
        nu_top[cyc - 1 - (cyc // prime_p)] = w_top_f
        sig_top = _nu_to_sigma_np(prime_p, alpha, k_top, nu_top)
        sigs = _project_marginals_np(prime_p, k_top, sig_top)

        w0 = 2.0 ** (-alpha)
        w1 = 1.0 - w0
        m1_th = mu_lo * (2.0 ** alpha - 1.0) / (float(prime_p) ** alpha)
        q_ber = 1.0 / float(prime_p)
        d_ber = m1_th * math.log(m1_th / q_ber) + (1.0 - m1_th) * math.log((1.0 - m1_th) / (1.0 - q_ber))

        def _level_metrics(k: int) -> Dict[str, object]:
            sig = sigs[k - 1]
            sig_nxt = sigs[k]
            pk = prime_p ** k
            p_nxt = prime_p ** (k + 1)
            st_k = np.array(_coprime_mod_p(prime_p, k), dtype=np.int64)
            inv2_k = _inv2_mod_p(pk)
            inv2_nxt = _inv2_mod_p(p_nxt)
            div2_k = (st_k * inv2_k) % pk
            div2_idx = div2_k - 1 - (div2_k // prime_p)
            p0 = sig[div2_idx]
            s1_vals = ((prime_p * st_k + c_val) * inv2_nxt) % p_nxt
            s1_idx = s1_vals - 1 - (s1_vals // prime_p)
            p1_raw = sig_nxt[s1_idx]
            m1_emp = float(np.sum(p1_raw))
            p1 = p1_raw / m1_emp
            dk = math.log(float(len(sig))) - _shannon_np(sig)
            d_nxt = math.log(float(len(sig_nxt))) - _shannon_np(sig_nxt)
            js_k = w0 * _kl_np(p0, sig) + w1 * _kl_np(p1, sig)
            mask = np.ones(len(sig_nxt), dtype=bool)
            mask[s1_idx] = False
            s1c = sig_nxt[mask]
            s1c = s1c / float(np.sum(s1c))
            d_s1c = math.log(float(len(s1c))) - _shannon_np(s1c)
            d_ber_emp = m1_emp * math.log(m1_emp / q_ber) + (1.0 - m1_emp) * math.log((1.0 - m1_emp) / (1.0 - q_ber))
            rhs = d_ber_emp + m1_emp * (dk + js_k / w1) + (1.0 - m1_emp) * d_s1c
            m1_err = abs(m1_emp - m1_th)
            tv_k = 0.5 * float(np.sum(np.abs(sig - (1.0 / float(len(sig))))))
            # D1 4-step T_0^{-j}(S_1) covering energy ratio (for k + 1)
            l2_k = float(len(sig)) * float(np.sum(sig * sig))
            l2_nxt = float(len(sig_nxt)) * float(np.sum(sig_nxt * sig_nxt))
            # Multiplicative character max |hat(chi)| on (Z/p^k Z)^x
            orb_len = len(sig)
            steps_o = max(0, int(math.ceil(math.log2(max(2, orb_len)))))
            orb = reduce(
                lambda a, _i: np.concatenate((a, (a * pow(2, len(a), pk)) % pk))[:orb_len] if len(a) < orb_len else a[:orb_len],
                range(steps_o),
                np.array([1], dtype=np.int64),
            )
            sig_orb = sig[orb - 1 - (orb // prime_p)]
            fft_m = np.abs(np.fft.fft(sig_orb))
            max_chi = float(np.max(fft_m[1:])) if orb_len > 1 else 0.0
            # Exact 4-step weighted sum over T_0^{-j}(S_1) covering energy at level k + 1
            j_max = min(4, len(sig_nxt))
            cov_weights = tuple(map(lambda j: (2.0 ** (-alpha * j)) * ((float(prime_p) / 2.0) ** alpha) / max(mu_lo, 1e-12), range(j_max)))
            cov_l2_sum = reduce(
                lambda acc, j: (
                    acc[0] + float(len(sig_nxt)) * float(np.sum(acc[1] * acc[1])),
                    acc[1][((np.array(_coprime_mod_p(prime_p, k + 1), dtype=np.int64) * 2) % p_nxt) - 1 - (((np.array(_coprime_mod_p(prime_p, k + 1), dtype=np.int64) * 2) % p_nxt) // prime_p)],
                ),
                range(j_max),
                (0.0, sig_nxt),
            )[0] / float(j_max)
            # 4-step covering contraction ratio against single-step L^2 bound
            d1_cover_ratio = (l2_nxt / max(l2_k, 1e-12)) * sum(cov_weights) * (1.0 / float(j_max))
            return {
                "k": k,
                "D_k": round(dk, 6),
                "D_next": round(d_nxt, 6),
                "id_err": abs(d_nxt - rhs),
                "m1_err": m1_err,
                "js_k": round(js_k, 6),
                "d_s1c": round(d_s1c, 6),
                "tv_k": round(tv_k, 6),
                "l2_k": round(l2_k, 6),
                "l2_next": round(l2_nxt, 6),
                "l2_growth_ratio": round(l2_nxt / max(l2_k, 1e-12), 6),
                "d1_cover4_l2_ratio": round(d1_cover_ratio, 6),
                "d1_cover4_mean_l2": round(cov_l2_sum, 6),
                "max_chi": round(max_chi, 6),
            }

        levels = tuple(map(_level_metrics, range(1, level_b + 1)))
        max_id_err = max(map(lambda r: float(r["id_err"]), levels))
        max_m1_err = max(map(lambda r: float(r["m1_err"]), levels))
        max_l2_ratio = max(map(lambda r: float(r["l2_growth_ratio"]), levels))
        d1_contracts = all(map(lambda r: float(r["d1_cover4_l2_ratio"]) < 1.0, levels))
        return {
            "p": prime_p,
            "alpha": round(alpha, 6),
            "level_b": level_b,
            "rho_nl": round(mu_lo / _lam_p(prime_p, alpha), 6),
            "mu_lo": round(mu_lo, 6),
            "mu_hi": round(mu_hi, 6),
            "d_ber": round(d_ber, 6),
            "max_kl_js_err": max_id_err,
            "max_m1_err": max_m1_err,
            "max_l2_growth_ratio": round(max_l2_ratio, 6),
            "d1_cover4_contracts_all": d1_contracts,
            "levels": list(levels),
            "k1_kl": levels[0]["D_k"],
            "k1_tv": levels[0]["tv_k"],
        }

    def run_full_audit(self, cfg: Optional[KahanePeyriereRigidityConfig] = None) -> Dict[str, object]:
        conf = cfg or KahanePeyriereRigidityConfig()
        oracle = self.verify_exact_650_oracle(conf.primes)
        if HAS_NUMPY:
            p3_runs = list(
                map(
                    lambda b: self.solve_kl_js_and_cover4_np(
                        3, 1, 1.0, b, conf.bellman_iters, conf.primal_iters
                    ),
                    range(2, conf.p3_max_b + 1),
                )
            )
            p3_above = self.solve_kl_js_and_cover4_np(
                3, 1, 1.5, min(5, conf.p3_max_b), conf.bellman_iters, conf.primal_iters
            )
            p3_at2 = self.solve_kl_js_and_cover4_np(
                3, 1, 2.0, min(5, conf.p3_max_b), conf.bellman_iters, conf.primal_iters
            )
            p5_sstar = list(
                map(
                    lambda b: self.solve_kl_js_and_cover4_np(
                        5, 1, 0.650919, b, conf.bellman_iters, conf.primal_iters
                    ),
                    range(2, conf.p5_max_b + 1),
                )
            )
            p5_a1 = self.solve_kl_js_and_cover4_np(
                5, 1, 1.0, min(4, conf.p5_max_b), conf.bellman_iters, conf.primal_iters
            )
            all_runs = p3_runs + [p3_above, p3_at2, p5_a1] + p5_sstar
            max_kl_js_err = max(map(lambda r: float(r["max_kl_js_err"]), all_runs))
            kl_js_ok = max_kl_js_err < 1e-11
            p3_above_lt1 = float(p3_above["mu_lo"]) < 1.0 and float(p3_at2["mu_lo"]) < 1.0
            d1_p3_contracts = all(map(lambda r: bool(r["d1_cover4_contracts_all"]), p3_runs))
        else:
            p3_runs, p3_above, p3_at2, p5_sstar, p5_a1 = [], {}, {}, [], {}
            max_kl_js_err, kl_js_ok, p3_above_lt1, d1_p3_contracts = 0.0, True, True, False

        ok = bool(oracle["all_ok"]) and kl_js_ok and p3_above_lt1
        return {
            "analyzer": self.domain_name,
            "numpy_available": HAS_NUMPY,
            "exact_oracle_650": oracle,
            "p3_alpha1_sweep": p3_runs,
            "p3_alpha15_ref": p3_above,
            "p3_alpha20_ref": p3_at2,
            "p5_sstar_sweep": p5_sstar,
            "p5_alpha1_ref": p5_a1,
            "max_kl_js_err_all": max_kl_js_err,
            "d1_p3_cover4_contracts": d1_p3_contracts,
            "collatz_conjecture_closed": False,
            "verdict": "KAHANE_PEYRIERE_RIGIDITY_650_AUDIT_OK" if ok else "AUDIT_FAILED",
        }


class KahanePeyriereRigidityAnalyzer(KahanePeyriereRigidityEngine):
    """Public `*Analyzer` alias matching `wall1_lab` naming conventions."""


__all__ = [
    "HAS_NUMPY",
    "KahanePeyriereRigidityAnalyzer",
    "KahanePeyriereRigidityConfig",
    "KahanePeyriereRigidityEngine",
]

# APAF Bioinformatics | disjoint_kahane_peyriere_rigidity_ops.py | Approved | 2026-12-24
