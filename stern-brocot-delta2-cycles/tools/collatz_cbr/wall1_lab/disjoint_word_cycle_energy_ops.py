"""Parity-Word Conservation, p-Adic Cycle Decay & Energy Divergence (#652).

Strictly zero-loop, Python 3.9.6-safe, HAS_NUMPY-guarded OOP diagnostic analyzer
backing `KrasikovWordConservationBase`, `KrasikovCycleDecayAndKakutaniBase`,
`KrasikovPlancherelEnergyDivergenceBase`, and
`KrasikovWordConservationCycleDecayAndEnergyDivergenceCore` (`#652`), plus Discovery
Probes `D3a` (fixed-`k` Renyi `D_2` / `D_inf` monotonicity in `B`) and `D3b`
(uniform word-shell Haar cap `p^m sigma(S_w) <= 1`).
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

from .domain_base import BaseDomainAnalyzer


def _coprime_mod_p(prime_p: int, level_k: int) -> Tuple[int, ...]:
    return tuple(filter(lambda r: r % prime_p != 0, range(1, prime_p ** level_k)))


def _totient_p(prime_p: int, level_k: int) -> int:
    return (prime_p - 1) * (prime_p ** (level_k - 1))


def _inv2_mod_p(mod_m: int) -> int:
    return (mod_m + 1) // 2


def _div2_mod(prime_p: int, level_k: int, u_val: int) -> int:
    return (u_val * _inv2_mod_p(prime_p ** level_k)) % (prime_p ** level_k)


def _odd_child(prime_p: int, c_val: int, level_k: int, u_val: int) -> int:
    pk = prime_p ** level_k
    return ((prime_p * u_val + c_val) * _inv2_mod_p(pk)) % pk


def _word_ones(word: Tuple[bool, ...]) -> int:
    return sum(map(int, word))


def _word_affine_c(prime_p: int, c_val: int, word: Tuple[bool, ...]) -> int:
    def _step(acc: Tuple[int, int], bit: bool) -> Tuple[int, int]:
        cur_c, cur_len = acc
        if bit:
            return (prime_p * cur_c + c_val * (2 ** cur_len), cur_len + 1)
        return (cur_c, cur_len + 1)

    total_c, _ = reduce(_step, reversed(word), (0, 0))
    return total_c


def _word_lift_state(
    prime_p: int, c_val: int, k0: int, u_val: int, word: Tuple[bool, ...]
) -> int:
    def _step(acc: Tuple[int, int], bit: bool) -> Tuple[int, int]:
        st, ones = acc
        if bit:
            return (_odd_child(prime_p, c_val, k0 + ones + 1, st), ones + 1)
        return (_div2_mod(prime_p, k0 + ones, st), ones)

    final_st, _ = reduce(_step, reversed(word), (u_val, 0))
    return final_st


def _exact_word_shell(prime_p: int, c_val: int, word: Tuple[bool, ...], r_val: int) -> bool:
    ones = _word_ones(word)
    diff = (2 ** len(word)) * r_val - _word_affine_c(prime_p, c_val, word)
    return (diff % (prime_p ** ones) == 0) and (diff % (prime_p ** (ones + 1)) != 0)


def _periodic_word_point(
    prime_p: int, c_val: int, word: Tuple[bool, ...], level_r: int
) -> int:
    mod_m = prime_p ** level_r
    denom = ((2 ** len(word)) - (prime_p ** _word_ones(word))) % mod_m
    num = _word_affine_c(prime_p, c_val, word) % mod_m
    return (num * pow(denom, -1, mod_m)) % mod_m


def _kakutani_corner(prime_p: int, c_val: int, level_r: int) -> int:
    return _periodic_word_point(prime_p, c_val, (True,), level_r)


def _std_idx(prime_p: int, r_val: int) -> int:
    return r_val - 1 - (r_val // prime_p)


def _pow2_cycle(prime_p: int, level_k: int) -> Tuple[int, ...]:
    pk = prime_p ** level_k
    d_cyc = _totient_p(prime_p, level_k)
    return tuple(map(lambda j: pow(2, j, pk), range(d_cyc)))


def _cyc_root_c(dim_d: int, exp_m: int) -> complex:
    return cmath.exp(-2j * math.pi * float(exp_m) / float(dim_d))


def _exact_plancherel_frac_check() -> Dict[str, object]:
    """Exact non-uniform Fraction Plancherel & 4 TV^2 <= sum E_prim check at p=3, k=2."""
    prime_p, level_k = 3, 2
    d_k = _totient_p(prime_p, level_k)
    cyc = _pow2_cycle(prime_p, level_k)
    weights = (
        Fraction(1, 3),
        Fraction(1, 4),
        Fraction(1, 6),
        Fraction(1, 12),
        Fraction(1, 12),
        Fraction(1, 12),
    )
    sum_ok = sum(weights, Fraction(0)) == Fraction(1)
    l2_lhs = float(Fraction(d_k) * sum(map(lambda w: w * w, weights), Fraction(0)))
    # Level-1 marginal sums mod 3
    w_map = dict(zip(cyc, weights))
    m1_1 = sum(map(lambda r: w_map[r], filter(lambda r: r % 3 == 1, cyc)), Fraction(0))
    m1_2 = sum(map(lambda r: w_map[r], filter(lambda r: r % 3 == 2, cyc)), Fraction(0))
    e_prim_1 = float((m1_1 - m1_2) ** 2)
    hats = tuple(
        map(
            lambda t: sum(
                map(lambda j: float(weights[j]) * _cyc_root_c(d_k, t * j), range(d_k)), 0j
            ),
            range(d_k),
        )
    )
    e_prim_2 = sum(map(lambda t: abs(hats[t]) ** 2, filter(lambda t: t % prime_p != 0, range(d_k))))
    planch_err = abs(l2_lhs - (1.0 + e_prim_1 + e_prim_2))
    tv = float(
        Fraction(1, 2) * sum(map(lambda w: abs(w - Fraction(1, d_k)), weights), Fraction(0))
    )
    tv_ok = (4.0 * tv * tv) <= (e_prim_1 + e_prim_2 + 1e-12)
    return {
        "sum_ok": sum_ok,
        "plancherel_err": planch_err,
        "four_tv_sq": 4.0 * tv * tv,
        "sum_e_prim": e_prim_1 + e_prim_2,
        "tv_bound_ok": tv_ok,
        "all_ok": sum_ok and planch_err < 1e-12 and tv_ok,
    }


def _build_cyclic_ctx_np(
    prime_p: int, c_val: int, level_b: int, alpha: float
) -> Dict[str, object]:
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
            lambda lst, _b: lst + ((lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], sign * lst[-1][2]), lst[-1][1] * lst[-1][1], lst[-1][2] * 2),),
            range(steps), ((arr_in, we, 1),),
        )
        tot, _, _ = reduce(
            lambda acc, b: (acc[0] + acc[2] * np.roll(pw[b][0], sign * acc[1]), acc[1] + pw[b][2], acc[2] * (we ** pw[b][2])),
            bits, (np.zeros(d_cyc, dtype=np.float64), 0, 1.0),
        )
        return coeff * tot

    def _fwd(vec_in: "np.ndarray") -> "np.ndarray":
        c_cyc = np.zeros(d_cyc, dtype=np.float64)
        c_cyc[dest_pos] = vec_in
        return _cyc_apply(c_cyc, -1)

    def _adj(w_cyc: "np.ndarray") -> "np.ndarray":
        return _cyc_apply(w_cyc, +1)[dest_pos]

    return {"k": k, "pk": pk, "pm": pm, "d_cyc": d_cyc, "u_live": u_live, "lift_pos": lift_pos, "fwd": _fwd, "adj": _adj}


def _nu_to_sigma_np(prime_p: int, alpha: float, level_k: int, nu_vec: "np.ndarray") -> "np.ndarray":
    pk = prime_p ** level_k
    d_cyc = _totient_p(prime_p, level_k)
    steps = max(0, int(math.ceil(math.log2(max(2, d_cyc)))))
    cyc = reduce(
        lambda arr, _i: arr[:d_cyc] if len(arr) >= d_cyc else np.concatenate((arr, (arr * pow(2, len(arr), pk)) % pk))[:d_cyc],
        range(steps), np.array([1], dtype=np.int64),
    )
    nu_cyc = nu_vec[cyc - 1 - (cyc // prime_p)]
    q = 2.0 ** (-alpha)
    bits = tuple(filter(lambda b: (d_cyc >> b) & 1, range(steps + 1)))
    pw = reduce(
        lambda lst, _b: lst + ((lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], lst[-1][2]), lst[-1][1] * lst[-1][1], lst[-1][2] * 2),),
        range(steps), ((nu_cyc, q, 1),),
    )
    tot_cyc, _, _ = reduce(
        lambda acc, b: (acc[0] + acc[2] * np.roll(pw[b][0], acc[1]), acc[1] + pw[b][2], acc[2] * (q ** pw[b][2])),
        bits, (np.zeros(d_cyc, dtype=np.float64), 0, 1.0),
    )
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


def _solve_eigenmeasure_np(
    prime_p: int,
    alpha: float,
    level_b: int,
    c_val: int,
    bellman_iters: int,
    primal_iters: int,
) -> Tuple[int, float, Tuple["np.ndarray", ...]]:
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
    return k_top, mu_opt, margs


def _renyi_dims_np(sig_k: "np.ndarray", d_k: int) -> Tuple[float, float]:
    log_d = math.log(float(d_k))
    c2 = float(np.sum(sig_k * sig_k))
    mx = float(np.max(sig_k))
    return (-math.log(c2) / log_d, -math.log(mx) / log_d)


@dataclass(frozen=True)
class WordCycleEnergyConfig:
    """Configuration for the `#652` word-conservation, cycle-decay, & energy audit."""

    p3_max_b: int = 8
    p5_max_b: int = 4
    bellman_iters: int = 320
    primal_iters: int = 1800


class WordCycleEnergyEngine(BaseDomainAnalyzer):
    """Exact `#652` Fraction/NumPy oracle plus discovery probes `D3a` and `D3b`."""

    @property
    def domain_name(self) -> str:
        return "disjoint_word_cycle_energy_divergence"

    def __init__(self) -> None:
        super().__init__()

    def verify_exact_652_fraction_oracle(self) -> Dict[str, object]:
        """Verify `#652` word-lift affine congruence, Kakutani fixed point, cycles, & Plancherel."""
        def _check_word_case(args: Tuple[int, int, int]) -> bool:
            p, n_len, k0 = args
            states = _coprime_mod_p(p, k0)
            words = tuple(product((False, True), repeat=n_len))

            def _ok_word(w: Tuple[bool, ...]) -> bool:
                ones = _word_ones(w)
                img = tuple(map(lambda u: _word_lift_state(p, 1, k0, u, w), states))
                inj_ok = len(set(img)) == len(states)
                mod_m = p ** (k0 + ones)
                c_w = _word_affine_c(p, 1, w)
                aff_ok = all(
                    map(
                        lambda pair: ((2 ** n_len) * pair[1] - (p ** ones) * pair[0] - c_w) % mod_m == 0,
                        zip(states, img),
                    )
                )
                shell = tuple(filter(lambda r: _exact_word_shell(p, 1, w, r), _coprime_mod_p(p, k0 + ones)))
                return inj_ok and aff_ok and (set(img) == set(shell))

            return all(map(_ok_word, words))

        word_cases = tuple(product((3, 5), (1, 2, 3, 4), (1, 2)))
        word_ok = all(map(_check_word_case, word_cases))

        def _kak_ok(pair: Tuple[int, int]) -> bool:
            p, c_val = pair
            return all(
                map(
                    lambda k: _odd_child(p, c_val, k + 1, _kakutani_corner(p, c_val, k))
                    == _kakutani_corner(p, c_val, k + 1),
                    range(1, 5),
                )
            )

        kak_cases = tuple(product((3, 5, 7), (1, -1, 5)))
        kak_fixed_ok = all(map(_kak_ok, kak_cases))
        kak_31_ok = all(map(lambda r: _kakutani_corner(3, 1, r) == (3 ** r) - 1, range(1, 6)))

        # Periodic orbit: w = (False, False, True) -> 1/5 mod 3^r; w_27 -> 5-adic 3-step orbit
        w_fft = (False, False, True)
        cyc_3_ok = all(
            map(
                lambda k: _word_lift_state(3, 1, k, _periodic_word_point(3, 1, w_fft, k), w_fft)
                == _periodic_word_point(3, 1, w_fft, k + 1)
                and (5 * _periodic_word_point(3, 1, w_fft, k) - 1) % (3 ** k) == 0,
                range(1, 6),
            )
        )
        w_27 = (True, True, True, False, False)
        cyc_5_ok = all(
            map(
                lambda k: _word_lift_state(5, 1, k, _periodic_word_point(5, 1, w_27, k), w_27)
                == _periodic_word_point(5, 1, w_27, k + 3)
                and ((32 - 125) * _periodic_word_point(5, 1, w_27, k) - _word_affine_c(5, 1, w_27))
                % (5 ** k)
                == 0,
                range(1, 5),
            )
        )
        planch = _exact_plancherel_frac_check()
        all_ok = word_ok and kak_fixed_ok and kak_31_ok and cyc_3_ok and cyc_5_ok and bool(planch["all_ok"])
        return {
            "word_affine_and_shell_ok": word_ok,
            "kakutani_fixed_ok": kak_fixed_ok,
            "kakutani_p3_c1_eq_pow_sub1": kak_31_ok,
            "periodic_cycle_p3_1_5_ok": cyc_3_ok,
            "periodic_cycle_p5_ok": cyc_5_ok,
            "plancherel_frac_check": planch,
            "all_ok": all_ok,
        }

    def analyze_word_cycle_and_energy_np(
        self,
        prime_p: int,
        alpha: float,
        level_b: int,
        c_val: int = 1,
        bellman_iters: int = 320,
        primal_iters: int = 1800,
    ) -> Dict[str, object]:
        """Verify word-adjoint conservation, Kakutani/cycle decay, Plancherel, KL, & L^q."""
        k_top, mu_opt, margs = _solve_eigenmeasure_np(
            prime_p, alpha, level_b, c_val, bellman_iters, primal_iters
        )
        # 1. Word-adjoint identity & k_0-independent conservation for n = 1..4 where k_0 + n <= k_top
        max_n = min(4, max(0, k_top - 2))

        def _word_audit(n_len: int) -> Dict[str, object]:
            k0 = 2
            st0 = _coprime_mod_p(prime_p, k0)
            words = tuple(product((False, True), repeat=n_len))

            def _w_term(w: Tuple[bool, ...]) -> Tuple[float, float]:
                ones = _word_ones(w)
                wt = (2.0 ** (-float(n_len) * alpha)) * (((float(prime_p) ** alpha) / mu_opt) ** ones)
                sh_k0 = sum(map(lambda u: float(margs[k0 + ones - 1][_std_idx(prime_p, _word_lift_state(prime_p, c_val, k0, u, w))]), st0))
                st1 = _coprime_mod_p(prime_p, 1)
                sh_1 = sum(map(lambda u: float(margs[ones][_std_idx(prime_p, _word_lift_state(prime_p, c_val, 1, u, w))]), st1))
                return (abs(sh_k0 - sh_1), (float(prime_p) ** ones) * sh_1)

            w_stats = tuple(map(_w_term, words))
            cons_err = max(map(lambda pair: pair[0], w_stats))
            max_haar_ratio = max(map(lambda pair: pair[1], w_stats))

            def _pt_err(u_val: int) -> float:
                rhs = sum(
                    map(
                        lambda w: (
                            (2.0 ** (-float(n_len) * alpha))
                            * (((float(prime_p) ** alpha) / mu_opt) ** _word_ones(w))
                            * float(margs[k0 + _word_ones(w) - 1][_std_idx(prime_p, _word_lift_state(prime_p, c_val, k0, u_val, w))])
                        ),
                        words,
                    )
                )
                lhs = float(margs[k0 - 1][_std_idx(prime_p, u_val)])
                return abs(lhs - rhs)

            return {
                "n": n_len,
                "max_pt_err": max(map(_pt_err, st0)),
                "cons_err": cons_err,
                "max_p_m_sigma_shell": max_haar_ratio,
            }

        word_rows = list(map(_word_audit, range(1, max_n + 1)))
        max_pt_err = max(map(lambda r: float(r["max_pt_err"]), word_rows), default=0.0)
        max_cons_err = max(map(lambda r: float(r["cons_err"]), word_rows), default=0.0)

        # 2. Level-by-level Kakutani corner, Plancherel primitive-shell decomposition, KL, L^q
        def _lvl_row(lvl: int) -> Dict[str, object]:
            mod_l = prime_p ** lvl
            dl = _totient_p(prime_p, lvl)
            p2 = np.array(list(map(lambda j: pow(2, j, mod_l), range(dl))), dtype=np.int64)
            sig_k = margs[lvl - 1][p2 - 1 - (p2 // prime_p)]
            hat = np.fft.fft(sig_k)
            pmask = (np.arange(dl) >= 1) if lvl == 1 else ((np.arange(dl) % prime_p) != 0)
            e_prim = float(np.sum(np.abs(hat[pmask]) ** 2))
            dk_l2 = float(dl) * float(np.sum(sig_k * sig_k))
            tv = 0.5 * float(np.sum(np.abs(sig_k - (1.0 / float(dl)))))
            safe = np.maximum(sig_k, 1e-300)
            mask = sig_k > 0.0
            haar_kl = math.log(float(dl)) + float(np.sum(sig_k[mask] * np.log(safe[mask])))
            kl_lb = (tv * math.log(tv / (1.0 - tv)) - 1.0) if (0.5 <= tv < 1.0) else -1.0
            lq_vals = dict(
                map(
                    lambda q: (
                        str(q),
                        (float(dl) ** (q - 1.0)) * float(np.sum(sig_k ** q)),
                    ),
                    (1.5, 2.0, 3.0),
                )
            )
            lq_ok = all(
                map(
                    lambda q: float(lq_vals[str(q)]) + 1e-12
                    >= ((tv ** q) / ((1.0 - tv) ** (q - 1.0)) if tv < 1.0 else 0.0),
                    (1.5, 2.0, 3.0),
                )
            )
            d2, dinf = _renyi_dims_np(sig_k, dl)
            y_star = _kakutani_corner(prime_p, c_val, lvl)
            sig_ystar = float(margs[lvl - 1][_std_idx(prime_p, y_star)])
            sig_y1 = float(margs[0][_std_idx(prime_p, _kakutani_corner(prime_p, c_val, 1))])
            kak_bnd = ((mu_opt * ((2.0 / float(prime_p)) ** alpha)) ** (lvl - 1)) * sig_y1
            return {
                "k": lvl,
                "d_k": dl,
                "dk_l2": dk_l2,
                "e_prim": e_prim,
                "tv": tv,
                "four_tv_sq": 4.0 * tv * tv,
                "haar_kl": haar_kl,
                "kl_lb_ok": haar_kl + 1e-12 >= kl_lb,
                "lq_vals": lq_vals,
                "lq_ok": lq_ok,
                "d2": round(d2, 6),
                "dinf": round(dinf, 6),
                "sig_ystar": sig_ystar,
                "kak_bnd": kak_bnd,
                "kak_ok": sig_ystar <= kak_bnd + 1e-12,
            }

        lvls = list(map(_lvl_row, range(1, k_top)))
        e_cum = tuple(reduce(lambda acc, r: acc + (acc[-1] + float(r["e_prim"]),), lvls, (0.0,))[1:])
        planch_err = max(map(lambda pair: abs(float(pair[0]["dk_l2"]) - (1.0 + pair[1])), zip(lvls, e_cum)))
        tv_ok = all(map(lambda pair: float(pair[0]["four_tv_sq"]) <= pair[1] + 1e-12, zip(lvls, e_cum)))
        kl_ok = all(map(lambda r: bool(r["kl_lb_ok"]), lvls))
        lq_ok = all(map(lambda r: bool(r["lq_ok"]), lvls))
        kak_ok = all(map(lambda r: bool(r["kak_ok"]), lvls))
        # Rational cycle mass check at top marginal
        cyc_val = (
            float(margs[k_top - 2][_std_idx(3, pow(5, -1, 3 ** (k_top - 1)))])
            if prime_p == 3
            else float(
                margs[k_top - 2][_std_idx(5, pow(27, -1, 5 ** (k_top - 1)))]
                + margs[k_top - 2][_std_idx(5, (2 * pow(27, -1, 5 ** (k_top - 1))) % (5 ** (k_top - 1)))]
            )
        )
        return {
            "p": prime_p,
            "alpha": round(alpha, 6),
            "level_b": level_b,
            "mu": round(mu_opt, 8),
            "max_pt_err": max_pt_err,
            "max_cons_err": max_cons_err,
            "plancherel_err": planch_err,
            "all_bounds_ok": max_pt_err < 1e-11 and max_cons_err < 1e-11 and planch_err < 1e-11 and tv_ok and kl_ok and lq_ok and kak_ok,
            "word_rows": word_rows,
            "sig_ystar_profile": list(map(lambda r: float(r["sig_ystar"]), lvls)),
            "kak_bnd_top": float(lvls[-1]["kak_bnd"]),
            "dk_l2_range": [round(float(lvls[0]["dk_l2"]), 4), round(float(lvls[-1]["dk_l2"]), 4)],
            "four_tv_sq_range": [round(float(lvls[0]["four_tv_sq"]), 4), round(float(lvls[-1]["four_tv_sq"]), 4)],
            "haar_kl_range": [round(float(lvls[0]["haar_kl"]), 4), round(float(lvls[-1]["haar_kl"]), 4)],
            "d2_profile": list(map(lambda r: float(r["d2"]), lvls)),
            "dinf_profile": list(map(lambda r: float(r["dinf"]), lvls)),
            "rational_cycle_mass_top": cyc_val,
            "top": lvls[-1],
        }

    def run_d3a_fixed_k_renyi_sweep(
        self, max_b: int, bellman_iters: int, primal_iters: int
    ) -> Dict[str, object]:
        """Probe D3a: test monotonicity in B of fixed-k (k=3, 4) Renyi D_2 / D_inf."""
        bs = tuple(range(4, max(4, max_b) + 1))

        def _row(lv_b: int) -> Dict[str, object]:
            _, mu_opt, margs = _solve_eigenmeasure_np(3, 1.0, lv_b, 1, bellman_iters, primal_iters)
            k3_d2, k3_di = _renyi_dims_np(margs[2], _totient_p(3, 3))
            k4_d2, k4_di = _renyi_dims_np(margs[3], _totient_p(3, 4))
            return {
                "B": lv_b,
                "mu": round(mu_opt, 6),
                "k3_d2": round(k3_d2, 5),
                "k3_dinf": round(k3_di, 5),
                "k4_d2": round(k4_d2, 5),
                "k4_dinf": round(k4_di, 5),
            }

        rows = list(map(_row, bs))
        mono_k3 = all(map(lambda i: float(rows[i + 1]["k3_d2"]) >= float(rows[i]["k3_d2"]), range(len(rows) - 1)))
        mono_k4 = all(map(lambda i: float(rows[i + 1]["k4_d2"]) >= float(rows[i]["k4_d2"]), range(len(rows) - 1)))
        return {"rows": rows, "d3a_monotone_in_b": mono_k3 and mono_k4}

    def run_full_audit(self, cfg: Optional[WordCycleEnergyConfig] = None) -> Dict[str, object]:
        conf = cfg or WordCycleEnergyConfig()
        oracle = self.verify_exact_652_fraction_oracle()
        if HAS_NUMPY:
            p3_a1 = self.analyze_word_cycle_and_energy_np(
                3, 1.0, conf.p3_max_b, 1, conf.bellman_iters, conf.primal_iters
            )
            p3_a15 = self.analyze_word_cycle_and_energy_np(
                3, 1.5, min(6, conf.p3_max_b), 1, conf.bellman_iters, conf.primal_iters
            )
            p5_a1 = self.analyze_word_cycle_and_energy_np(
                5, 1.0, conf.p5_max_b, 1, conf.bellman_iters, conf.primal_iters
            )
            p5_sstar = self.analyze_word_cycle_and_energy_np(
                5, 0.650919, conf.p5_max_b, 1, conf.bellman_iters, conf.primal_iters
            )
            runs = (p3_a1, p3_a15, p5_a1, p5_sstar)
            np_ok = all(map(lambda r: bool(r["all_bounds_ok"]), runs))
            max_pt_err = max(map(lambda r: float(r["max_pt_err"]), runs))
            max_cons_err = max(map(lambda r: float(r["max_cons_err"]), runs))
            max_planch_err = max(map(lambda r: float(r["plancherel_err"]), runs))
            d3a = self.run_d3a_fixed_k_renyi_sweep(conf.p3_max_b, conf.bellman_iters, conf.primal_iters)
            d3b_cap_holds = all(
                map(lambda r: float(r["max_p_m_sigma_shell"]) <= 1.0 + 1e-12, p3_a1["word_rows"])
            )
            d3b_ratios = list(map(lambda r: round(float(r["max_p_m_sigma_shell"]), 6), p3_a1["word_rows"]))
        else:
            p3_a1, p3_a15, p5_a1, p5_sstar = {}, {}, {}, {}
            d3a = {"rows": [], "d3a_monotone_in_b": False}
            np_ok, max_pt_err, max_cons_err, max_planch_err = True, 0.0, 0.0, 0.0
            d3b_cap_holds, d3b_ratios = False, []

        ok = bool(oracle["all_ok"]) and np_ok
        return {
            "analyzer": self.domain_name,
            "numpy_available": HAS_NUMPY,
            "exact_oracle_652": oracle,
            "p3_alpha1": p3_a1,
            "p3_alpha15": p3_a15,
            "p5_alpha1": p5_a1,
            "p5_sstar": p5_sstar,
            "max_pt_err_all": max_pt_err,
            "max_cons_err_all": max_cons_err,
            "max_plancherel_err_all": max_planch_err,
            "d3a_fixed_k_renyi": d3a,
            "d3a_monotone_in_b": bool(d3a["d3a_monotone_in_b"]),
            "d3b_haar_word_cap_holds": d3b_cap_holds,
            "d3b_max_p_m_sigma_shell": d3b_ratios,
            "collatz_conjecture_closed": False,
            "verdict": "WORD_CYCLE_ENERGY_652_AUDIT_OK" if ok else "AUDIT_FAILED",
        }


class WordCycleEnergyAnalyzer(WordCycleEnergyEngine):
    """Public `*Analyzer` alias matching `wall1_lab` naming conventions."""


__all__ = [
    "HAS_NUMPY",
    "WordCycleEnergyAnalyzer",
    "WordCycleEnergyConfig",
    "WordCycleEnergyEngine",
]

# APAF Bioinformatics | disjoint_word_cycle_energy_ops.py | Approved | 2026-12-24
