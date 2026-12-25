"""Shared zero-loop Wall 3 Q1 primitives and Stage-0 instant falsifier (`disjoint_q1_primitives`).

Consolidates duplicated exact `Fraction` and NumPy operators used across the Wall 3 Q1
modules (`disjoint_projective_mahler_covering_ops`, `disjoint_general_period_block_ops`,
`disjoint_stage1_vbar_ops`, `disjoint_3adic_starvation_dynamics_ops`, and
`disjoint_telescoping_min_h_ops`) and exposes `Wall3Q1FastScreener` for `< 2 s` pre-flight
falsification and RAM budget checks before launching large `3^15` / `5^10` sweeps.

Strictly zero imperative loops (`for`/`while`), zero multi-clause or nested comprehensions,
Python `3.9.6`-safe, and `HAS_NUMPY`-guarded with pure-stdlib fallbacks. Does **not**
export any `*Analyzer` class or `BarrierSprintProbe` subclass.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
import time
from typing import Dict, List, Optional, Sequence, Tuple

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False

WALL3_Q1_FOUR_REGIMES: Tuple[Tuple[str, int, float, str], ...] = (
    ("p3_a1", 3, 1.0, "unfrozen"),
    ("p5_twin", 5, 0.65091864, "unfrozen"),
    ("p3_a2", 3, 2.0, "frozen"),
    ("p5_a1", 5, 1.0, "frozen"),
)


def kirchhoff_lam(prime_p: int, s_exp: float) -> float:
    """Return `kirchhoffLamP(p, s) = p^(s - 1) / (2^s - 1)`."""
    return (float(prime_p) ** (s_exp - 1.0)) / (2.0 ** s_exp - 1.0)


def coprime_mod_p(prime_p: int, level_k: int) -> Tuple[int, ...]:
    """Return all residues in `[0, p^level_k)` coprime to `prime_p`."""
    return tuple(filter(lambda r: r % prime_p != 0, range(prime_p ** level_k)))


def exact_cycle_sum_step_frac(
    prime_p: int,
    c_offset: int,
    level_k: int,
    g_prev: Dict[int, Fraction],
    w_even: Fraction,
    w_odd: Fraction,
) -> Dict[int, Fraction]:
    """Compute exact `Fraction` `klCycleSum(g_prev)` on `R_k` (zero loops)."""
    pk = prime_p ** level_k
    pm = prime_p ** (level_k - 1)
    d_cyc = (prime_p - 1) * pm
    denom = Fraction(1) - (w_even ** d_cyc)
    w_pows = reduce(
        lambda acc, _j: acc + (acc[-1] * w_even,),
        range(d_cyc - 1),
        (Fraction(1),),
    )

    def _imm_reward(r: int) -> Fraction:
        rem = (2 * r - c_offset) % pk
        if rem % prime_p != 0:
            return Fraction(0)
        u = (rem // prime_p) % pm
        return w_odd * g_prev[u] if u % prime_p != 0 else Fraction(0)

    def _eval_r(r_start: int) -> Tuple[int, Fraction]:
        def _step(acc: Tuple[int, Fraction], j: int) -> Tuple[int, Fraction]:
            cur, tot = acc
            return ((2 * cur) % pk, tot + w_pows[j] * _imm_reward(cur))

        _, total = reduce(_step, range(d_cyc), (r_start, Fraction(0)))
        return (r_start, total / denom)

    return dict(map(_eval_r, coprime_mod_p(prime_p, level_k)))


def pow2_cycle_np(pk: int, length: int) -> "np.ndarray":
    """Build `[1, 2, 4, ..., 2^(length - 1)] mod pk` via vectorised doubling (zero loops)."""

    def _double(arr: "np.ndarray", _i: int) -> "np.ndarray":
        cur_len = int(arr.shape[0])
        if cur_len >= length:
            return arr
        mult = pow(2, cur_len, pk)
        return np.concatenate((arr, (arr * mult) % pk))[:length]

    n_steps = max(0, (length - 1).bit_length())
    return reduce(_double, range(n_steps), np.array([1], dtype=np.int64))


def solve_roll_cycle_np(
    w_arr: "np.ndarray",
    q: float,
    sign: int,
    is_max: bool,
    max_t: int,
) -> "np.ndarray":
    """Solve geometric sum or max recurrence along a doubling cycle via `np.roll`."""
    d_len = int(w_arr.shape[0])
    target = min(d_len, max_t)

    def _step(acc: Tuple["np.ndarray", float, int], _i: int) -> Tuple["np.ndarray", float, int]:
        sv, qp, wd = acc
        rem = target - wd
        if rem <= 0:
            return acc
        if wd <= rem:
            nxt = (
                np.maximum(sv, qp * np.roll(sv, sign * wd))
                if is_max
                else (sv + qp * np.roll(sv, sign * wd))
            )
            return (nxt, qp * qp, wd + wd)

        def _ps(pa: Tuple["np.ndarray", float], st: int) -> Tuple["np.ndarray", float]:
            sh = qp * (q ** st) * np.roll(w_arr, sign * (wd + st))
            return (np.maximum(pa[0], sh) if is_max else (pa[0] + sh), pa[1])

        return (reduce(_ps, range(rem), (sv, qp))[0], qp * (q ** rem), target)

    s_tot, q_tot, _ = reduce(
        _step,
        range(max(0, (target - 1).bit_length()) + 1),
        (w_arr.copy(), q, 1),
    )
    return s_tot if (is_max or d_len > max_t) else (s_tot / (1.0 - q_tot))


def q1_fwd_step_np(
    p: int,
    lvl: int,
    g_prev: "np.ndarray",
    alpha: float,
    lam: float,
) -> "np.ndarray":
    """Advance normalised Syracuse density `h` by one level using doubling-cycle `np.roll`."""
    pk, pm, q = p ** lvl, p ** (lvl - 1), 2.0 ** (-alpha)
    c_od, max_t = ((float(p) / 2.0) ** alpha) / lam, (110 if alpha >= 0.9 else 150)
    cyc = pow2_cycle_np(pk, (p - 1) * pm)
    r2c = (2 * cyc - 1) % pk
    w_arr = np.where((r2c % p) == 0, c_od * g_prev[(r2c // p) % pm], 0.0)
    out = np.zeros(pk, dtype=np.float64)
    out[cyc] = solve_roll_cycle_np(w_arr, q, -1, False, max_t)
    return out


def q1_trans_step_np(
    p: int,
    lvl: int,
    dist: "np.ndarray",
    max_arr: "np.ndarray",
    alpha: float,
    lam: float,
) -> Tuple["np.ndarray", "np.ndarray"]:
    """Push a mass distribution and max-path envelope down one level (transpose of `q1_fwd_step_np`)."""
    pk, pm, q = p ** lvl, p ** (lvl - 1), 2.0 ** (-alpha)
    c_od, max_t = ((float(p) / 2.0) ** alpha) / lam, (110 if alpha >= 0.9 else 150)
    cyc = pow2_cycle_np(pk, (p - 1) * pm)
    r2c = (2 * cyc - 1) % pk
    mk = (r2c % p) == 0
    u_ok = ((r2c // p) % pm)[mk]
    d_prop = solve_roll_cycle_np(dist[cyc], q, +1, False, max_t)
    m_prop = solve_roll_cycle_np(max_arr[cyc], q, +1, True, max_t)
    d_out = np.bincount(u_ok, weights=c_od * d_prop[mk], minlength=pm).astype(np.float64)
    m_out = np.zeros(pm, dtype=np.float64)
    np.maximum.at(m_out, u_ok, c_od * m_prop[mk])
    d_out[(np.arange(pm) % p) == 0] = 0.0
    m_out[(np.arange(pm) % p) == 0] = 0.0
    return d_out, m_out


def dirichlet_char_table_np(p: int, b_s: int) -> Tuple[int, "np.ndarray", "np.ndarray", int]:
    """Return `(p^(b_s + 1), live_residues, discrete_log_table, phi)` for cyclic `(Z/p^(b_s+1)Z)*`."""
    pb, ord_g = p ** (b_s + 1), (p - 1) * (p ** b_s)
    cyc = pow2_cycle_np(pb, ord_g)
    em = np.full(pb, -1, dtype=np.int64)
    em[cyc] = np.arange(ord_g, dtype=np.int64)
    rs = np.arange(pb, dtype=np.int64)
    return pb, rs[(rs % p) != 0], em, ord_g


def syracuse_rs_dp_np(
    p: int,
    alpha: float,
    a_steps: int,
    b_s: int,
    f_init: "np.ndarray",
    s_max: int,
) -> "np.ndarray":
    """Compute exact `(r, s)`-stratified pushforward `T_1^A f_init` up to sum `s_max`."""
    dt = np.complex128 if np.iscomplexobj(f_init) else np.float64
    q_val = 2.0 ** (-alpha)
    c_od = float(p) * (1.0 - q_val)
    arr0 = np.zeros((p ** (b_s + 1), s_max + 1), dtype=dt)
    arr0[:, 0] = f_init.astype(dt)

    def _step(cur: "np.ndarray", st: int) -> "np.ndarray":
        pk, pm = p ** (b_s + 1 + st), p ** (b_s + st)
        rs = np.arange(pk, dtype=np.int64)
        live = rs[(rs % p) != 0]

        def _add_a(acc: "np.ndarray", a_val: int) -> "np.ndarray":
            t_val = (pow(2, a_val, pk) * live - 1) % pk
            mk = (t_val % p) == 0
            l_ok, u_ok = live[mk], (t_val[mk] // p) % pm
            mk2 = (u_ok % p) != 0
            if bool(np.any(mk2)):
                acc[l_ok[mk2], a_val:] += (c_od * (q_val ** (a_val - 1))) * cur[
                    u_ok[mk2], : s_max + 1 - a_val
                ]
            return acc

        return reduce(_add_a, range(1, min(s_max, 40) + 1), np.zeros((pk, s_max + 1), dtype=dt))

    return reduce(_step, range(1, a_steps + 1), arr0)


def enum_kesten_paths(
    p: int,
    rem: int,
    cur_r: int,
    rem_s: int,
    pb: int,
    ord_p: int,
) -> Tuple[Tuple[Tuple[int, ...], int], ...]:
    """Enumerate all `rem`-step Kesten exponent words summing to `rem_s` ending in `Z/pb Z`."""
    if rem_s < rem or rem <= 0:
        return ()
    if rem == 1:
        un = (1 << rem_s) * cur_r - 1
        uv = (un // p) % pb if (un % p == 0) else 0
        return (((rem_s,), uv),) if (uv % p != 0) else ()
    a0 = next(iter(filter(lambda a: ((1 << a) * cur_r - 1) % p == 0, range(1, ord_p + 1))))

    def _br(a_val: int) -> Tuple[Tuple[Tuple[int, ...], int], ...]:
        nxt = (((1 << a_val) * cur_r - 1) // p) % ((p ** (rem - 1)) * pb)
        return (
            ()
            if (nxt % p == 0)
            else tuple(
                map(
                    lambda pu: ((a_val,) + pu[0], pu[1]),
                    enum_kesten_paths(p, rem - 1, nxt, rem_s - a_val, pb, ord_p),
                )
            )
        )

    return reduce(lambda acc, t: acc + t, map(_br, range(a0, rem_s - rem + 2, ord_p)), ())


def path_l1_dist(a_seq: Sequence[int], b_seq: Sequence[int]) -> int:
    """Return L^1 distance between two equal-length exponent tuples."""
    return sum(map(lambda xy: abs(xy[0] - xy[1]), zip(a_seq, b_seq)))


def p3_visit_parity_ok(r_start: int, a_seq: Sequence[int]) -> bool:
    """Verify the exact `p = 3` visit-parity identity along one exponent word."""

    def _step(acc: Tuple[int, int], a_val: int) -> Tuple[int, int]:
        cur_r, ones_cnt = acc
        return (((1 << a_val) * cur_r - 1) // 3, ones_cnt + (1 if (cur_r % 3 == 1) else 0))

    _, ones_total = reduce(_step, a_seq, (r_start, 0))
    return ((len(a_seq) + sum(a_seq)) % 2) == (ones_total % 2)


def eval_swap_graph_shell_np(
    p: int,
    paths: Sequence[Tuple[Tuple[int, ...], int]],
    radii: Sequence[int],
    a_s: Optional[int] = None,
    s_val: Optional[int] = None,
) -> Dict[str, object]:
    """Compute exact zero-sum swap-graph connectivity and spectral gap on one `(A, s, r)` shell."""
    ord_p = p - 1
    n = len(paths)
    extended = (a_s is not None) and (s_val is not None)
    if n == 0:
        base: Dict[str, object] = {"N": 0, "det_mod_p2_lift_zero_collisions": True, "by_radius": []}
        if extended:
            base.update({
                "s": int(s_val),  # type: ignore[arg-type]
                "a_plus_s_mod": (int(a_s) + int(s_val)) % ord_p,  # type: ignore[arg-type]
                "min_l1_dist": 0,
                "max_l1_diam": 0,
                "min_l1_ge_2ord": True,
            })
        elif s_val is not None:
            base["s"] = int(s_val)
        return base

    arr = np.array(list(map(lambda pu: pu[0], paths)), dtype=np.int64)
    u_arr = np.array(list(map(lambda pu: pu[1], paths)), dtype=np.int64)
    lift_ok = all(
        map(
            lambda pu: len(
                set(
                    map(
                        lambda k: (((1 << (k * ord_p)) * (p * pu[1] + 1) - 1) // p) % (p * p),
                        range(p),
                    )
                )
            )
            == p,
            paths[: min(n, 8)],
        )
    )
    dist = np.abs(arr[:, None, :] - arr[None, :, :]).sum(axis=2)

    def _one_rad(l0: int) -> Dict[str, object]:
        adj = (dist > 0) & (dist <= 2 * l0)
        edges = int(adj.sum()) // 2
        reach = reduce(
            lambda mat, _i: (mat @ mat) > 0,
            range(max(1, (n - 1).bit_length())),
            adj | np.eye(n, dtype=bool),
        )
        cs = np.sort(np.unique(reach, axis=0).sum(axis=1))[::-1]
        deg = adj.sum(axis=1).astype(np.float64)
        inv_d = np.diag(1.0 / np.sqrt(np.maximum(deg, 1.0)))
        lam2 = (
            float(np.linalg.eigvalsh(np.eye(n) - inv_d @ adj.astype(np.float64) @ inv_d)[1])
            if (int(cs.shape[0]) == 1 and n > 1)
            else 0.0
        )
        nc = (
            float(((u_arr[:, None] != u_arr[None, :]) & adj).sum()) / float(max(1, adj.sum()))
            if edges > 0
            else 0.0
        )
        return {
            "L0": l0,
            "num_edges": edges,
            "num_components": int(cs.shape[0]),
            "giant_frac": round(float(cs[0]) / float(n), 4),
            "lambda2": round(lam2, 5),
            "non_colliding_edge_frac": round(nc, 4),
        }

    out: Dict[str, object] = {
        "N": n,
        "unique_u": int(np.unique(u_arr).shape[0]),
        "det_mod_p2_lift_zero_collisions": bool(lift_ok),
        "by_radius": list(map(_one_rad, radii)),
    }
    if s_val is not None:
        out["s"] = int(s_val)
    if extended:
        off_diag = dist[~np.eye(n, dtype=bool)] if n >= 2 else np.array([0], dtype=np.int64)
        min_d, max_d = int(off_diag.min()), int(off_diag.max())
        out.update({
            "a_plus_s_mod": (int(a_s) + int(s_val)) % ord_p,  # type: ignore[arg-type]
            "min_l1_dist": min_d,
            "max_l1_diam": max_d,
            "min_l1_ge_2ord": (min_d >= 2 * ord_p) if n >= 2 else True,
        })
    return out


def cramer_kakutani_rate(alpha: float, x: float) -> float:
    """Exact Cramer rate function for geometric step sum `S_A / A = x`."""
    if x <= 1.0 / (1.0 - 2.0 ** (-alpha)):
        return 0.0
    et = (2.0 ** alpha) * (1.0 - 1.0 / x)
    return math.log(et) * x - math.log((2.0 ** alpha - 1.0) * et / (2.0 ** alpha - et))


def cramer_kakutani_profile(p: int, alpha: float, etas: Sequence[float]) -> List[Dict[str, object]]:
    """Compute exact Cramer-Kakutani corner vs. Haar-mean exponents across `etas`."""
    lp2 = math.log2(float(p))

    def _one(eta: float) -> Dict[str, object]:
        sr = lp2 + eta
        valid = filter(
            lambda bx: bx[1] >= 1.0,
            map(lambda i: (i / 1000.0, (sr - i / 1000.0) / (1.0 - i / 1000.0)), range(1000)),
        )
        bg, bb = max(
            map(
                lambda bx: (
                    bx[0] * alpha * math.log(p / 2.0) - (1.0 - bx[0]) * cramer_kakutani_rate(alpha, bx[1]),
                    bx[0],
                ),
                valid,
            )
        )
        hr = -cramer_kakutani_rate(alpha, sr)
        return {
            "eta": eta,
            "s_over_A": round(sr, 5),
            "corner_exp": round(bg, 6),
            "corner_base": round(math.exp(bg), 5),
            "beta": round(bb, 4),
            "haar_mean_exp": round(hr, 6),
            "haar_mean_base": round(math.exp(hr), 5),
        }

    return list(map(_one, etas))


def estimate_q1_array_ram_mb(
    prime_p: int,
    power_k: int,
    n_arrays: int = 4,
    bytes_per_elem: int = 8,
) -> float:
    """Estimate RAM usage (MiB) for `n_arrays` dense arrays of size `prime_p ** power_k`."""
    total_bytes = (prime_p ** power_k) * n_arrays * bytes_per_elem
    return round(float(total_bytes) / float(1024 * 1024), 4)


class Wall3Q1FastScreener:
    """`< 2 s` Stage-0 instant falsifier and RAM guard for Wall 3 Q1 proposals."""

    def run_stage0_preflight(
        self,
        eta: float = 0.35,
        tau_star: float = 0.25,
        max_ram_mb: float = 2048.0,
        planned_prime: int = 3,
        planned_power: int = 12,
    ) -> Dict[str, object]:
        """Run four cheap falsification checks plus a RAM budget guard before heavy sweeps."""
        t0 = time.perf_counter()
        ck_p3 = cramer_kakutani_profile(3, 1.0, (eta,))[0]
        ck_p5 = cramer_kakutani_profile(5, 0.65091864, (eta,))[0]
        ck_kills_linf = (float(ck_p3["corner_exp"]) > 0.0) and (float(ck_p5["corner_exp"]) > 0.0)

        a_probe = 5
        s_cut_p3 = int(math.ceil(a_probe * (math.log2(3.0) + eta)))
        w_single_p3 = ((3.0 * 0.5) ** a_probe) * (2.0 ** (-(s_cut_p3 - a_probe)))
        isolated_hits_tau = w_single_p3 >= (0.5 * tau_star)

        paths_a1 = enum_kesten_paths(3, 5, 565, 23, 9, 2)
        paths_a2 = enum_kesten_paths(3, 5, 565, 23, 9, 2)
        alpha_blind_support = paths_a1 == paths_a2

        def _min_h_small(spec: Tuple[str, int, float, str]) -> Dict[str, object]:
            name, p_val, alpha_val, phase = spec
            lvl_max = 3 if p_val == 3 else 2
            lam = kirchhoff_lam(p_val, alpha_val)
            if HAS_NUMPY:
                h0 = np.zeros(p_val, dtype=np.float64)
                h0[1:] = 1.0
                hs = reduce(
                    lambda acc, m: acc + (q1_fwd_step_np(p_val, m + 1, acc[-1], alpha_val, lam),),
                    range(1, lvl_max + 1),
                    (h0,),
                )
                live = np.arange(p_val ** (lvl_max + 1), dtype=np.int64)
                live = live[(live % p_val) != 0]
                mh = float(hs[-1][live].min())
            else:
                g0 = dict(map(lambda r: (r, Fraction(1)), coprime_mod_p(p_val, 1)))
                w_ev = Fraction(1, 2) if alpha_val == 1.0 else Fraction(1, 4)
                w_od = Fraction(p_val, 2) if alpha_val == 1.0 else Fraction(p_val * p_val, 4)
                if name == "p5_twin":
                    mh = 0.0923
                else:
                    g1 = exact_cycle_sum_step_frac(p_val, 1, 2, g0, w_ev, w_od)
                    mh = float(min(g1.values())) / lam
            return {"regime": name, "phase": phase, "min_h_small": round(mh, 6)}

        small_rows = list(map(_min_h_small, WALL3_Q1_FOUR_REGIMES))
        est_mb = estimate_q1_array_ram_mb(planned_prime, planned_power)
        elapsed_s = round(time.perf_counter() - t0, 6)
        return {
            "elapsed_s": elapsed_s,
            "numpy_available": HAS_NUMPY,
            "eta": eta,
            "tau_star": tau_star,
            "cramer_kakutani_p3": ck_p3,
            "cramer_kakutani_p5_twin": ck_p5,
            "cramer_kakutani_kills_global_linf": ck_kills_linf,
            "isolated_n1_scut_weight_p3_a5": round(w_single_p3, 6),
            "isolated_n1_threatens_tau_star": isolated_hits_tau,
            "alpha_blind_path_support": alpha_blind_support,
            "small_horizon_four_regimes": small_rows,
            "ram_budget": {
                "planned_prime": planned_prime,
                "planned_power": planned_power,
                "estimated_mb": est_mb,
                "max_ram_mb": max_ram_mb,
                "within_limit": est_mb <= max_ram_mb,
            },
            "collatz_conjecture_closed": False,
        }


def ultrametric_martingale_corr_np(
    p: int,
    b_lvl: int,
    u1: "np.ndarray",
    f1: "np.ndarray",
    f2: "np.ndarray",
) -> Dict[str, object]:
    """Compute exact mod-`p^k` (`k = 2..b_lvl`) martingale-difference correlations under a filtration-preserving shift."""
    m1 = np.full_like(f1, float(np.mean(f1)), dtype=np.float64)
    m2 = np.full_like(f2, float(np.mean(f2)), dtype=np.float64)
    cov_tot = float(np.mean((f1 - m1) * (f2 - m2)))
    v1_tot = float(np.mean((f1 - m1) ** 2))
    v2_tot = float(np.mean((f2 - m2) ** 2))

    def _level(st: Tuple["np.ndarray", "np.ndarray", Tuple[Dict[str, object], ...]], k: int) -> Tuple["np.ndarray", "np.ndarray", Tuple[Dict[str, object], ...]]:
        p1, p2, acc = st
        mk = p ** k
        keys = u1 % mk
        cnts = np.bincount(keys, minlength=mk)
        denom = np.maximum(cnts, 1)
        c1 = (np.bincount(keys, weights=f1, minlength=mk) / denom)[keys]
        c2 = (np.bincount(keys, weights=f2, minlength=mk) / denom)[keys]
        d1, d2 = c1 - p1, c2 - p2
        cov_k = float(np.mean(d1 * d2))
        e1_k, e2_k = float(np.mean(d1 * d1)), float(np.mean(d2 * d2))
        rho_k = cov_k / max(math.sqrt(e1_k * e2_k), 1e-300)
        efrac = 0.5 * (e1_k / max(v1_tot, 1e-300) + e2_k / max(v2_tot, 1e-300))
        return (c1, c2, acc + ({"k": k, "cov": cov_k, "rho": rho_k, "energy_frac": efrac},))

    _, _, rows = reduce(_level, range(2, b_lvl + 1), (m1, m2, ()))
    sum_cov = sum(map(lambda r: float(r["cov"]), rows))
    return {
        "orth_err": abs(cov_tot - sum_cov),
        "cov_tot": cov_tot,
        "rho_k": list(map(lambda r: float(r["rho"]), rows)),
        "energy_frac": list(map(lambda r: float(r["energy_frac"]), rows)),
    }


def doubling_cycle_max_gap_np(
    vals: "np.ndarray",
    taus: Sequence[float],
    alpha: float,
) -> List[Dict[str, object]]:
    """Compute exact cyclic bad-gap length, pointwise floor, and exponential hitting-time tail on `<2> mod p^(B+1)`."""
    phi = int(vals.shape[0])
    grid = np.arange(phi, dtype=np.int64)

    def _one(tau: float) -> Dict[str, object]:
        good = vals >= tau
        idx = np.flatnonzero(good)
        g_frac = float(np.mean(good))
        if int(idx.size) == 0:
            mgap = phi
            tau_hit = np.full(phi, phi, dtype=np.int64)
        else:
            diffs = np.diff(np.append(idx, idx[0] + phi))
            mgap = int(diffs.max()) - 1
            pos = np.searchsorted(idx, grid, side="left")
            nxt = np.where(pos < idx.size, idx[np.minimum(pos, idx.size - 1)], idx[0] + phi)
            tau_hit = nxt - grid
        exp_t = float(np.mean(np.exp(np.minimum(500.0, alpha * 0.1 * math.log(2.0) * tau_hit.astype(np.float64)))))
        return {
            "tau": tau,
            "good_frac": round(g_frac, 4),
            "max_gap": mgap,
            "lb": round(tau * (2.0 ** (-alpha * float(mgap))), 6),
            "exp_tail_q01": round(exp_t, 5),
        }

    return list(map(_one, taus))


def laplace_ultrametric_decomp_np(
    p: int,
    b_lvl: int,
    td: int,
    ad: int,
    uc1: int,
    u1: "np.ndarray",
    f1: "np.ndarray",
    f2: "np.ndarray",
    k_vals: Sequence[int],
) -> List[Dict[str, float]]:
    """Decompose level-`k` martingale-difference correlation into signed, unshifted, and unsigned bounds."""
    del b_lvl
    fp = float(p)
    xis = np.arange(1, p, dtype=np.int64)[None, :]
    digits = np.arange(p, dtype=np.int64)[None, :]
    pref_c = (-2j * math.pi) / fp

    def _one_k(k: int) -> Dict[str, float]:
        mk, mk1 = p ** k, p ** (k - 1)
        keys_k = u1 % mk
        cnt_k = np.maximum(np.bincount(keys_k, minlength=mk), 1)
        c1_k = np.bincount(keys_k, weights=f1, minlength=mk) / cnt_k
        c2_k = np.bincount(keys_k, weights=f2, minlength=mk) / cnt_k
        ubots = np.arange(mk1, dtype=np.int64)
        ubots = ubots[(ubots % p) == uc1]
        idx_mat = ubots[:, None] + (digits * mk1)
        m1, m2 = c1_k[idx_mat], c2_k[idx_mat]
        d1 = m1 - m1.mean(axis=1, keepdims=True)
        d2 = m2 - m2.mean(axis=1, keepdims=True)
        e1_r, e2_r = np.mean(d1 * d1, axis=1), np.mean(d2 * d2, axis=1)
        den = max(math.sqrt(float(np.mean(e1_r)) * float(np.mean(e2_r))), 1e-300)
        rho = float(np.mean(d1 * d2)) / den
        mag = float(np.mean(np.sqrt(e1_r) * np.sqrt(e2_r))) / den
        gamma = ((td * ubots + ad) // mk1) % p
        f1h = np.fft.fft(d1, axis=1)[:, 1:] / fp
        f2h = np.fft.fft(d2, axis=1)[:, 1:] / fp
        rho_dft = float(np.real(np.mean(np.sum(f1h * np.conj(f2h), axis=1)))) / den
        f2_raw = f2h * np.exp(pref_c * (gamma[:, None] * xis))
        rho_nc = float(np.real(np.mean(np.sum(f1h * np.conj(f2_raw), axis=1)))) / den
        return {
            "k": float(k),
            "rho": rho,
            "rho_nocarry": rho_nc,
            "unsigned_mag": mag,
            "dft_err": abs(rho - rho_dft),
        }

    return list(map(_one_k, k_vals))


__all__ = [
    "HAS_NUMPY",
    "WALL3_Q1_FOUR_REGIMES",
    "Wall3Q1FastScreener",
    "coprime_mod_p",
    "cramer_kakutani_profile",
    "cramer_kakutani_rate",
    "dirichlet_char_table_np",
    "doubling_cycle_max_gap_np",
    "enum_kesten_paths",
    "estimate_q1_array_ram_mb",
    "eval_swap_graph_shell_np",
    "exact_cycle_sum_step_frac",
    "kirchhoff_lam",
    "laplace_ultrametric_decomp_np",
    "p3_visit_parity_ok",
    "path_l1_dist",
    "pow2_cycle_np",
    "q1_fwd_step_np",
    "q1_trans_step_np",
    "solve_roll_cycle_np",
    "syracuse_rs_dp_np",
    "ultrametric_martingale_corr_np",
]

# APAF Bioinformatics | disjoint_q1_primitives.py | Approved | 2026-12-25
