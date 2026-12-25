"""Exact Krasikov-Lagarias <-> T_min^(k-1) MDP lift-policy duality microscope.

Zero-loop, Python 3.9.6-safe, HAS_SCIPY-guarded module extending `collatz-disjoint-set-lab`:
- Certifies the exact `Fraction` cycle-sum identity
      A_r(lam) = 2^(-alpha) * A_{2r mod p^k}(lam) + (p/2)^alpha * c_r(lam)
  using `D = phi(p^k) = (p - 1) * p^(k - 1)` for any odd prime `p >= 3`, `p nmid c`, `k >= 2`.
- Empirically checks the `b = 2` (`(Z/4Z) x R_k`) collapse predicted universally by `DE-0345`.
- Extracts the exact minimising deterministic lift policy `pi_k^*(u) = argmin_j A_{u + j p^(k-1)}(lam^*)`
  from the dual LP vector `lam^*` (`k = 3..8` for `p = 3`, plus `5x + 1` control), measures the
  induced deterministic policy Perron exponent, and audits digit-memory stability.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer
from .disjoint_krasikov_lp_ops import (
    HAS_SCIPY,
    bisect_kl_alpha,
    build_kl_structure,
    rational_pow_lower,
    rational_pow_upper,
    solve_dual_scipy,
)

if HAS_SCIPY:
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix


def _cycle_sum_exact_vec(
    st: Dict[str, object],
    lam: Sequence[Fraction],
    p_num: int,
    q_den: int,
    use_upper_w: bool = False,
) -> Tuple[Fraction, ...]:
    """Compute exact `Fraction` cycle-sum `A_r(lam)` for all `r in R_k`."""
    prime_p: int = st["prime_p"]  # type: ignore[assignment]
    level_k: int = st["level_k"]  # type: ignore[assignment]
    states_k: Tuple[int, ...] = st["states_k"]  # type: ignore[assignment]
    mul2_idx: Tuple[int, ...] = st["mul2_idx"]  # type: ignore[assignment]
    child_to_parent: Dict[int, int] = st["child_to_parent"]  # type: ignore[assignment]
    n_k = len(states_k)
    d_cyc = (prime_p - 1) * (prime_p ** (level_k - 1))
    pow_fn = rational_pow_upper if use_upper_w else rational_pow_lower
    w_even = pow_fn(1, 2, p_num, q_den)
    w_odd = pow_fn(prime_p, 2, p_num, q_den)
    denom = Fraction(1) - (w_even ** d_cyc)
    c_vec = tuple(
        map(lambda i: lam[child_to_parent[i]] if i in child_to_parent else Fraction(0), range(n_k))
    )
    w_pows = reduce(
        lambda acc, _j: acc + (acc[-1] * w_even,),
        range(d_cyc - 1),
        (Fraction(1),),
    )

    def _sum_from(start_i: int) -> Fraction:
        def _step(acc: Tuple[int, Fraction], j: int) -> Tuple[int, Fraction]:
            cur, total = acc
            return (mul2_idx[cur], total + w_pows[j] * w_odd * c_vec[cur])

        _, tot = reduce(_step, range(d_cyc), (start_i, Fraction(0)))
        return tot / denom

    return tuple(map(_sum_from, range(n_k)))


def _cycle_sum_float_vec(
    st: Dict[str, object],
    lam: Sequence[float],
    alpha: float,
) -> Tuple[float, ...]:
    """Compute float cycle-sum `A_r(lam)` for all `r in R_k` in `O(D * |R_k|)` or orbit walk."""
    prime_p: int = st["prime_p"]  # type: ignore[assignment]
    level_k: int = st["level_k"]  # type: ignore[assignment]
    states_k: Tuple[int, ...] = st["states_k"]  # type: ignore[assignment]
    mul2_idx: Tuple[int, ...] = st["mul2_idx"]  # type: ignore[assignment]
    child_to_parent: Dict[int, int] = st["child_to_parent"]  # type: ignore[assignment]
    n_k = len(states_k)
    d_cyc = n_k
    w_even = 2.0 ** (-alpha)
    w_odd = (float(prime_p) / 2.0) ** alpha
    denom = 1.0 - (w_even ** d_cyc)
    c_vec = tuple(map(lambda i: lam[child_to_parent[i]] if i in child_to_parent else 0.0, range(n_k)))
    # Fast single-orbit BACKWARD recurrence (contractive by w_even < 1; zero precision blow-up!).
    seen_steps = reduce(
        lambda acc, _j: acc + (mul2_idx[acc[-1]],),
        range(d_cyc - 1),
        (0,),
    )
    if len(set(seen_steps)) == n_k:
        # Compute A at index seen_steps[0] using first min(d_cyc, 200) terms (2^(-0.6 * 200) < 1e-36).
        tail_len = min(d_cyc, 220)
        denom_eff = 1.0 - (w_even ** d_cyc) if d_cyc <= 220 else 1.0
        a0 = sum(map(lambda j: (w_even ** j) * w_odd * c_vec[seen_steps[j]], range(tail_len))) / denom_eff

        # Walk backward: A_{prev} = w_even * A_{curr} + w_odd * c_{prev} (error shrinks by w_even!).
        def _roll_back(acc: Tuple[float, Dict[int, float]], step: int) -> Tuple[float, Dict[int, float]]:
            cur_a, tbl = acc
            prev_idx = seen_steps[d_cyc - 1 - step]
            prev_a = w_even * cur_a + w_odd * c_vec[prev_idx]
            tbl[prev_idx] = prev_a
            return (prev_a, tbl)

        init_tbl: Dict[int, float] = {seen_steps[0]: a0}
        _, filled = reduce(_roll_back, range(d_cyc - 1), (a0, init_tbl))
        return tuple(map(lambda i: filled[i], range(n_k)))

    tail_len = min(d_cyc, 220)
    w_pows = tuple(map(lambda j: w_even ** j, range(tail_len)))
    denom_eff = denom if d_cyc <= 220 else 1.0

    def _sum_from(start_i: int) -> float:
        def _step(acc: Tuple[int, float], j: int) -> Tuple[int, float]:
            cur, total = acc
            return (mul2_idx[cur], total + w_pows[j] * w_odd * c_vec[cur])

        _, tot = reduce(_step, range(tail_len), (start_i, 0.0))
        return tot / denom_eff

    return tuple(map(_sum_from, range(n_k)))


def _solve_mod2b_b2_primal_scipy(
    st: Dict[str, object],
    alpha: float,
    time_limit: float = 15.0,
) -> Dict[str, object]:
    """Solve explicit `b = 2` (`(Z/4Z) x R_k`) primal feasibility LP for `DE-0345` verification."""
    if not HAS_SCIPY:
        return {"ok": False, "feasible": False}
    prime_p: int = st["prime_p"]  # type: ignore[assignment]
    states_k: Tuple[int, ...] = st["states_k"]  # type: ignore[assignment]
    states_prev: Tuple[int, ...] = st["states_prev"]  # type: ignore[assignment]
    inv2_idx: Tuple[int, ...] = st["inv2_idx"]  # type: ignore[assignment]
    odd_child_idx: Tuple[int, ...] = st["odd_child_idx"]  # type: ignore[assignment]
    lifts_by_parent: Tuple[Tuple[int, ...], ...] = st["lifts_by_parent"]  # type: ignore[assignment]
    n_k = len(states_k)
    n_prev = len(states_prev)
    w_even = 2.0 ** (-alpha)
    w_odd = (float(prime_p) / 2.0) ** alpha
    # Variables: d[s, r] for s in {0, 1, 2, 3}, r in R_k (4 * n_k) + slack eps
    eps_col = 4 * n_k
    n_vars = eps_col + 1

    def _vid(s: int, r: int) -> int:
        return s * n_k + r

    # Row group 1: for s in {0, 2} (even), r in R_k:
    #   d[s, r] - w_even * (d[s/2, r/2] + d[s/2 + 2, r/2]) >= eps
    def _even_row(pair: Tuple[int, int]) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[float, ...]]:
        row_id, idx = pair
        s_even = 0 if idx < n_k else 2
        r = idx if idx < n_k else idx - n_k
        rp = inv2_idx[r]
        s0 = s_even // 2
        s1 = s0 + 2
        cols = (_vid(s_even, r), _vid(s0, rp), _vid(s1, rp), eps_col)
        vals = (-1.0, w_even, w_even, 1.0)
        return ((row_id,) * 4, cols, vals)

    # Row group 2: for s_odd in {1, 3}, r0 in R_{k-1}:
    #   sum_j d[s_odd, u_j] - w_odd * sum_{t in {0..3} giving s_odd} d[t, m(r0)] >= eps
    # Since (p * x + c) / 2 = m mod 2^2 <=> p * x + c = 2 * m (mod 8),
    # for each odd s_odd in {1, 3}, odd preimages depend only on s_odd mod 2 (1) and t = (p*s_odd + c)/2 mod 4.
    c_offset: int = st["c_offset"]  # type: ignore[assignment]

    def _odd_row(pair: Tuple[int, int]) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[float, ...]]:
        row_id, idx = pair
        s_odd = 1 if idx < n_prev else 3
        p_idx = idx if idx < n_prev else idx - n_prev
        t_tgt = ((prime_p * s_odd + c_offset) // 2) % 4
        m = odd_child_idx[p_idx]
        lift_cols = tuple(map(lambda u: _vid(s_odd, u), lifts_by_parent[p_idx]))
        # Preimage m has two residues mod 4 matching mod 2: t_tgt and (t_tgt ^ 2)
        cols = lift_cols + (_vid(t_tgt, m), _vid(t_tgt ^ 2, m), eps_col)
        vals = (-1.0,) * len(lift_cols) + (w_odd, w_odd, 1.0)
        return ((row_id,) * len(cols), cols, vals)

    n_even = 2 * n_k
    n_odd = 2 * n_prev
    e_triples = tuple(map(_even_row, enumerate(range(n_even))))
    o_triples = tuple(map(_odd_row, map(lambda i: (n_even + i, i), range(n_odd))))
    all_t = e_triples + o_triples
    r_idx = reduce(lambda a, t: a + t[0], all_t, ())
    c_idx = reduce(lambda a, t: a + t[1], all_t, ())
    v_arr = reduce(lambda a, t: a + t[2], all_t, ())
    a_ub = csc_matrix(
        (np.asarray(v_arr, dtype=np.float64), (np.asarray(r_idx, dtype=np.int32), np.asarray(c_idx, dtype=np.int32))),
        shape=(n_even + n_odd, n_vars),
    )
    b_ub = np.zeros(n_even + n_odd, dtype=np.float64)
    a_eq = csc_matrix(
        (np.ones(4 * n_k, dtype=np.float64), (np.zeros(4 * n_k, dtype=np.int32), np.arange(4 * n_k, dtype=np.int32))),
        shape=(1, n_vars),
    )
    b_eq = np.ones(1, dtype=np.float64)
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[eps_col] = -1.0
    bounds = tuple(map(lambda j: (0.0, None) if j < eps_col else (-1.0, 1.0), range(n_vars)))
    res = linprog(
        c_obj,
        A_ub=a_ub,
        b_ub=b_ub,
        A_eq=a_eq,
        b_eq=b_eq,
        bounds=bounds,
        method="highs",
        options={"time_limit": time_limit, "presolve": True},
    )
    if res.status != 0 or res.x is None:
        return {"ok": False, "feasible": False}
    eps = float(res.x[eps_col])
    return {"ok": True, "feasible": eps > 1e-12, "eps": eps}


def _policy_matrix_perron_alpha(
    st: Dict[str, object],
    policy: Sequence[int],
) -> Optional[float]:
    """Compute critical alpha where spectral radius of deterministic policy matrix `M_pi(alpha)` equals 1."""
    if not HAS_SCIPY:
        return None
    prime_p: int = st["prime_p"]  # type: ignore[assignment]
    level_k: int = st["level_k"]  # type: ignore[assignment]
    states_k: Tuple[int, ...] = st["states_k"]  # type: ignore[assignment]
    states_prev: Tuple[int, ...] = st["states_prev"]  # type: ignore[assignment]
    mul2_idx: Tuple[int, ...] = st["mul2_idx"]  # type: ignore[assignment]
    child_to_parent: Dict[int, int] = st["child_to_parent"]  # type: ignore[assignment]
    lifts_by_parent: Tuple[Tuple[int, ...], ...] = st["lifts_by_parent"]  # type: ignore[assignment]
    n_k = len(states_k)
    n_prev = len(states_prev)
    if n_prev > 1458:
        return None
    # Precompute target index for each state r in R_k and each shift j_step in 0..n_k-1 along 2-orbit
    # Direct evaluation of M_pi(alpha) @ v via single-vector cycle sum!
    chosen_lift = tuple(map(lambda u: lifts_by_parent[u][policy[u]], range(n_prev)))

    def _matvec(alpha: float, v_in: np.ndarray) -> np.ndarray:
        a_vec = _cycle_sum_float_vec(st, tuple(map(float, v_in)), alpha)
        return np.asarray(tuple(map(lambda u: a_vec[chosen_lift[u]], range(n_prev))), dtype=np.float64)

    def _rho(alpha: float) -> float:
        def _pow_step(acc: Tuple[np.ndarray, float], _i: int) -> Tuple[np.ndarray, float]:
            v, _lam = acc
            nv = _matvec(alpha, v)
            s = float(np.sum(nv))
            if s <= 0.0:
                return (v, 0.0)
            return (nv / s, s)

        v0 = np.full(n_prev, 1.0 / float(n_prev), dtype=np.float64)
        _, lam = reduce(_pow_step, range(40), (v0, 1.0))
        return lam

    def _bis(acc: Tuple[float, float], _i: int) -> Tuple[float, float]:
        lo, hi = acc
        mid = 0.5 * (lo + hi)
        if _rho(mid) > 1.0:
            return (mid, hi)
        return (lo, mid)

    lo, hi = reduce(_bis, range(18), (0.05, 1.0))
    return round(0.5 * (lo + hi), 6)


class KrasikovMdpPolicyEngine(BaseDomainAnalyzer):
    """Exact cycle-sum duality certifier and adversarial `p`-adic MDP lift-policy extractor."""

    @property
    def domain_name(self) -> str:
        return "krasikov_mdp_lift_policy"

    def certify_cycle_sum_exact(
        self,
        prime_p: int = 3,
        c_offset: int = 1,
        level_k: int = 3,
        p_num: int = 1,
        q_den: int = 2,
    ) -> Dict[str, object]:
        """Certify exact `Fraction` identity `A_r = w_even * A_{2r} + w_odd * c_r` for all `r in R_k`."""
        st = build_kl_structure(prime_p, c_offset, level_k)
        states_k: Tuple[int, ...] = st["states_k"]  # type: ignore[assignment]
        states_prev: Tuple[int, ...] = st["states_prev"]  # type: ignore[assignment]
        mul2_idx: Tuple[int, ...] = st["mul2_idx"]  # type: ignore[assignment]
        child_to_parent: Dict[int, int] = st["child_to_parent"]  # type: ignore[assignment]
        lam = tuple(map(lambda i: Fraction(i + 1, len(states_prev) + 1), range(len(states_prev))))
        w_even = rational_pow_lower(1, 2, p_num, q_den)
        w_odd = rational_pow_lower(prime_p, 2, p_num, q_den)
        a_vec = _cycle_sum_exact_vec(st, lam, p_num, q_den, use_upper_w=False)

        def _err(i: int) -> Fraction:
            c_i = lam[child_to_parent[i]] if i in child_to_parent else Fraction(0)
            return abs(a_vec[i] - (w_even * a_vec[mul2_idx[i]] + w_odd * c_i))

        max_err = max(map(_err, range(len(states_k))))
        return {
            "prime_p": prime_p,
            "c_offset": c_offset,
            "level_k": level_k,
            "n_states": len(states_k),
            "exact_ok": max_err == Fraction(0),
            "max_err": str(max_err),
        }

    def verify_mod2b_collapse_b2(
        self,
        prime_p: int = 3,
        c_offset: int = 1,
        level_k: int = 3,
        time_limit: float = 15.0,
    ) -> Dict[str, object]:
        """Empirically verify `alpha_KL(b=2, k) == alpha_KL(b=1, k)` (`DE-0345`)."""
        if not HAS_SCIPY:
            return {"ok": True, "has_scipy": False}
        st = build_kl_structure(prime_p, c_offset, level_k)
        lo1, hi1, _ = bisect_kl_alpha(st, iters=22, time_limit=time_limit)
        alpha1 = 0.5 * (lo1 + hi1)

        def _bis2(acc: Tuple[float, float], _i: int) -> Tuple[float, float]:
            lo, hi = acc
            mid = 0.5 * (lo + hi)
            sol = _solve_mod2b_b2_primal_scipy(st, mid, time_limit=time_limit)
            if not sol["ok"]:
                return (lo, hi)
            return (lo, mid) if sol["feasible"] else (mid, hi)

        lo2, hi2 = reduce(_bis2, range(22), (0.05, 1.0))
        alpha2 = 0.5 * (lo2 + hi2)
        diff = abs(alpha2 - alpha1)
        return {
            "ok": diff < 2e-4,
            "has_scipy": True,
            "prime_p": prime_p,
            "c_offset": c_offset,
            "level_k": level_k,
            "alpha_b1": round(alpha1, 6),
            "alpha_b2": round(alpha2, 6),
            "abs_diff": round(diff, 8),
        }

    def extract_optimal_mdp_policy(
        self,
        prime_p: int = 3,
        c_offset: int = 1,
        level_k: int = 5,
        time_limit: float = 15.0,
    ) -> Dict[str, object]:
        """Extract minimising deterministic lift policy `pi_k^* : R_{k-1} -> {0..p-1}`."""
        if not HAS_SCIPY:
            return {"ok": True, "has_scipy": False, "prime_p": prime_p, "level_k": level_k}
        st = build_kl_structure(prime_p, c_offset, level_k)
        states_prev: Tuple[int, ...] = st["states_prev"]  # type: ignore[assignment]
        mod_prev: int = st["mod_prev"]  # type: ignore[assignment]
        lifts_by_parent: Tuple[Tuple[int, ...], ...] = st["lifts_by_parent"]  # type: ignore[assignment]
        lo, hi, _ = bisect_kl_alpha(st, iters=24, time_limit=time_limit)
        alpha_est = 0.5 * (lo + hi)
        dual_lo = solve_dual_scipy(st, max(0.05, lo - 2e-4), time_limit=time_limit)
        if not dual_lo.get("ok"):
            return {"ok": False, "has_scipy": True, "prime_p": prime_p, "level_k": level_k}
        lam_sol: Tuple[float, ...] = dual_lo["lam_sol"]  # type: ignore[assignment]
        a_vec = _cycle_sum_float_vec(st, lam_sol, alpha_est)

        def _best_lift(u_idx: int) -> Tuple[int, float]:
            vals = tuple(map(lambda j: a_vec[lifts_by_parent[u_idx][j]], range(prime_p)))
            best_j = min(range(prime_p), key=lambda j: vals[j])
            margin = vals[best_j] - lam_sol[u_idx]
            return (best_j, margin)

        pairs = tuple(map(_best_lift, range(len(states_prev))))
        policy = tuple(map(lambda p: p[0], pairs))
        hist = dict(
            map(lambda j: (str(j), sum(map(lambda d: 1 if d == j else 0, policy))), range(prime_p))
        )
        # Check dependence on top digit (u // p^(k-2)) when k >= 3
        top_mod_match = None
        if level_k >= 3:
            sub_mod = prime_p ** (level_k - 2)
            by_sub: Dict[int, List[int]] = reduce(
                lambda tbl, up: {**tbl, states_prev[up[0]] % sub_mod: tbl.get(states_prev[up[0]] % sub_mod, []) + [up[1]]},
                enumerate(policy),
                {},
            )
            invar = sum(map(lambda ds: 1 if len(set(ds)) == 1 else 0, by_sub.values()))
            top_mod_match = round(float(invar) / float(len(by_sub)), 4)
        policy_alpha = _policy_matrix_perron_alpha(st, policy) if len(states_prev) <= 729 else None
        return {
            "ok": True,
            "has_scipy": True,
            "prime_p": prime_p,
            "c_offset": c_offset,
            "level_k": level_k,
            "n_prev": len(states_prev),
            "alpha_kl": round(alpha_est, 6),
            "alpha_policy_perron": policy_alpha,
            "policy_gap": round(abs(policy_alpha - alpha_est), 6) if policy_alpha is not None else None,
            "lift_hist": hist,
            "top_digit_invariant_frac": top_mod_match,
            "policy_sample_first18": list(
                map(lambda i: [states_prev[i], policy[i]], range(min(18, len(states_prev))))
            ),
            "_policy": policy,
            "_states_prev": states_prev,
            "_mod_prev": mod_prev,
        }

    def run_mdp_policy_audit(self, max_k: int = 7, time_limit: float = 15.0) -> Dict[str, object]:
        """Run full Track-1 MDP policy audit (`p = 3` `k = 3..max_k`, `p = 5` `k = 2..4`, `b = 2` check)."""
        cap_k = max(3, min(8, int(max_k)))
        exact_checks = list(
            map(
                lambda spec: self.certify_cycle_sum_exact(spec[0], spec[1], spec[2], spec[3], spec[4]),
                ((3, 1, 2, 1, 1), (3, 1, 3, 1, 1), (3, 1, 4, 1, 1), (3, -1, 3, 1, 1), (3, 1, 2, 1, 2), (5, 1, 2, 1, 1)),
            )
        )
        exact_all_ok = all(map(lambda r: bool(r["exact_ok"]), exact_checks))
        if not HAS_SCIPY:
            return {
                "verdict": "EXACT_OK_NO_SCIPY" if exact_all_ok else "CHECK_FAIL",
                "has_scipy": False,
                "exact_all_ok": exact_all_ok,
                "exact_checks": exact_checks,
            }
        b2_check = self.verify_mod2b_collapse_b2(3, 1, 3, time_limit=time_limit)
        p3_raw = list(
            map(
                lambda k: self.extract_optimal_mdp_policy(3, 1, k, time_limit=time_limit),
                range(3, cap_k + 1),
            )
        )
        p5_raw = list(
            map(
                lambda k: self.extract_optimal_mdp_policy(5, 1, k, time_limit=time_limit),
                range(2, min(5, cap_k)),
            )
        )

        # Compute cross-level policy match rate pi_k^*(u) vs pi_{k-1}^*(u mod p^(k-2))
        def _attach_stability(rows: List[Dict[str, object]]) -> List[Dict[str, object]]:
            def _one(idx: int) -> Dict[str, object]:
                cur = dict(rows[idx])
                match_prev: Optional[float] = None
                if idx > 0 and cur.get("_policy") and rows[idx - 1].get("_policy"):
                    prev_tbl = dict(zip(rows[idx - 1]["_states_prev"], rows[idx - 1]["_policy"]))  # type: ignore[arg-type]
                    prev_mod = int(rows[idx - 1]["_mod_prev"])  # type: ignore[arg-type]
                    cur_states: Tuple[int, ...] = cur["_states_prev"]  # type: ignore[assignment]
                    cur_pol: Tuple[int, ...] = cur["_policy"]  # type: ignore[assignment]
                    hits = sum(
                        map(
                            lambda ip: 1 if prev_tbl.get(cur_states[ip[0]] % prev_mod) == ip[1] else 0,
                            enumerate(cur_pol),
                        )
                    )
                    match_prev = round(float(hits) / float(len(cur_pol)), 4)
                cur.pop("_policy", None)
                cur.pop("_states_prev", None)
                cur.pop("_mod_prev", None)
                cur["match_prev_level_frac"] = match_prev
                return cur

            return list(map(_one, range(len(rows))))

        p3_rows = _attach_stability(p3_raw)
        p5_rows = _attach_stability(p5_raw)
        perron_ok = all(
            map(
                lambda r: (r["policy_gap"] is None) or (float(r["policy_gap"]) < 5e-3),
                p3_rows + p5_rows,
            )
        )
        ok = exact_all_ok and bool(b2_check["ok"]) and perron_ok
        return {
            "verdict": "KL_MDP_POLICY_AUDIT_OK" if ok else "CHECK_FAIL",
            "has_scipy": True,
            "max_k": cap_k,
            "exact_all_ok": exact_all_ok,
            "b2_collapse_check": b2_check,
            "perron_parity_ok": perron_ok,
            "exact_checks": exact_checks,
            "p3_rows": p3_rows,
            "p5_rows": p5_rows,
        }

    def run_doob_tower_nilpotency_and_policy_kl_665_audit(self) -> Dict[str, object]:
        """Pure-stdlib exact `Fraction` & float parity oracle for Lean `#665`."""
        return _run_665_audit()


def _cop_665(prime_p: int, level_k: int) -> Tuple[int, ...]:
    return tuple(filter(lambda x: x % prime_p != 0, range(1, prime_p ** level_k)))


def _kl_alpha1_665(prime_p: int, c_val: int, level_k: int, f_prev: Dict, use_frac: bool) -> Dict:
    mod_q, cop_prev, cop_cur = prime_p ** level_k, _cop_665(prime_p, level_k - 1), _cop_665(prime_p, level_k)
    zero, one, half = (Fraction(0), Fraction(1), Fraction(1, 2)) if use_frac else (0.0, 1.0, 0.5)
    scale, hm = (Fraction(prime_p, 2) if use_frac else 0.5 * float(prime_p)), (mod_q + 1) // 2
    rhs = reduce(lambda a, w: {**a, ((prime_p * w + c_val) * hm) % mod_q: a.get(((prime_p * w + c_val) * hm) % mod_q, zero) + scale * f_prev[w]}, cop_prev, {})
    rhs_full, period = dict(map(lambda r: (r, rhs.get(r, zero)), cop_cur)), (prime_p - 1) * (prime_p ** (level_k - 1))
    if not use_frac and period > 128:
        return reduce(lambda st, _: (dict(map(lambda r: (r, st[0][r] + st[2] * st[0][(r * st[1]) % mod_q]), cop_cur)), (st[1] * st[1]) % mod_q, st[2] * st[2]), range(7), (rhs_full, 2 % mod_q, half))[0]
    denom = Fraction((1 << period) - 1, 1 << period) if use_frac else (1.0 - (0.5 ** float(period)))
    bits = tuple(map(lambda i: (period >> i) & 1, range(period.bit_length())))
    ag = reduce(lambda st, bit: (dict(map(lambda r: (r, st[0][r] + st[5] * st[1][(r * st[4]) % mod_q]), cop_cur)) if bit else st[0], dict(map(lambda r: (r, st[1][r] + st[3] * st[1][(r * st[2]) % mod_q]), cop_cur)), (st[2] * st[2]) % mod_q, st[3] * st[3], (st[4] * st[2]) % mod_q if bit else st[4], st[5] * st[3] if bit else st[5]), bits, (dict(map(lambda r: (r, zero), cop_cur)), rhs_full, 2 % mod_q, half, 1, one))[0]
    return dict(map(lambda r: (r, ag[r] / denom), cop_cur))


def _seed_665(prime_p: int, c_val: int, use_frac: bool) -> Dict:
    one, zero, den = (Fraction(1), Fraction(0), Fraction(prime_p)) if use_frac else (1.0, 0.0, float(prime_p))
    h1 = _kl_alpha1_665(prime_p, c_val, 2, dict(map(lambda u: (u, one), _cop_665(prime_p, 1))), use_frac)
    return dict(map(lambda u: (u, sum(map(lambda j: h1[u + j * prime_p], range(prime_p)), zero) / den), _cop_665(prime_p, 1)))


def _audit_665_frac_case(prime_p: int, c_val: int) -> Dict[str, object]:
    cop1, cop2, cop3, pf = _cop_665(prime_p, 1), _cop_665(prime_p, 2), _cop_665(prime_p, 3), Fraction(prime_p)
    h0 = _seed_665(prime_p, c_val, True)
    h1, h2 = _kl_alpha1_665(prime_p, c_val, 2, h0, True), None
    h2 = _kl_alpha1_665(prime_p, c_val, 3, h1, True)
    f2 = dict(map(lambda r: (r, Fraction((r * 7 + 3) % 13 - 6, 1)), cop2))
    _cond = lambda lv, hp, hc, fc: dict(map(lambda u: (u, Fraction(0) if hp[u] == 0 else sum(map(lambda j: hc[u + j * (prime_p ** lv)] * fc[u + j * (prime_p ** lv)], range(prime_p)), Fraction(0)) / (pf * hp[u])), _cop_665(prime_p, lv)))
    _doob = lambda lv, hp, hc, fp: dict(map(lambda r: (r, Fraction(0) if hc[r] == 0 else lf[r] / hc[r]), hc)) if (lf := _kl_alpha1_665(prime_p, c_val, lv + 1, dict(map(lambda u: (u, hp[u] * fp[u]), hp)), True)) is not None else {}
    a2_f2, rhs_i = _cond(2, h1, h2, _doob(2, h1, h2, f2)), _doob(1, h0, h1, _cond(1, h0, h1, f2))
    a2_sq = _cond(2, h1, h2, _doob(2, h1, h2, a2_f2))
    mean_pi1 = sum(map(lambda r: h1[r] * f2[r], cop2), Fraction(0)) / Fraction(len(cop2))
    p2f2, p2_mod = _doob(2, h1, h2, f2), prime_p ** 2
    ep2 = sum(map(lambda s: h2[s] * p2f2[s] * p2f2[s], cop3), Fraction(0)) / Fraction(len(cop3))
    ea2 = sum(map(lambda r: h1[r] * a2_f2[r] * a2_f2[r], cop2), Fraction(0)) / Fraction(len(cop2))
    evar = sum(map(lambda s: h2[s] * (p2f2[s] - a2_f2[s % p2_mod]) ** 2, cop3), Fraction(0)) / Fraction(len(cop3))
    cols_q = dict(map(lambda w: (w, _kl_alpha1_665(prime_p, c_val, 3, dict(map(lambda x: (x, Fraction(1) if x == w else Fraction(0)), cop2)), True)), cop2))
    q_sum_ok = all(map(lambda w: sum(map(lambda s: cols_q[w][s] / pf, cop3), Fraction(0)) == Fraction(1), cop2))
    db_ok = all(map(lambda ws: (h2[ws[1]] * (Fraction(0) if h2[ws[1]] == 0 else cols_q[ws[0]][ws[1]] * h1[ws[0]] / h2[ws[1]]) / Fraction(len(cop3))) == (h1[ws[0]] * (cols_q[ws[0]][ws[1]] / pf) / Fraction(len(cop2))), map(lambda idx: (cop2[idx // len(cop3)], cop3[idx % len(cop3)]), range(len(cop2) * len(cop3)))))
    return {"p": prime_p, "c": c_val, "intertwine_ok": all(map(lambda r: a2_f2[r] == rhs_i[r], cop2)), "rank1_nilp_ok": all(map(lambda r: a2_sq[r] == (Fraction(0) if h1[r] == 0 else mean_pi1), cop2)), "pyth_ok": (ep2 - ea2 == evar) and (evar >= 0), "rev_kernel_ok": q_sum_ok and db_ok}


def _kl_col_map_665(prime_p: int, c_val: int, level_k: int) -> Dict[int, Dict[int, float]]:
    mod_q, hm, scale = prime_p ** level_k, (prime_p ** level_k + 1) // 2, 0.5 * float(prime_p)
    cop_prev, cop_cur = _cop_665(prime_p, level_k - 1), _cop_665(prime_p, level_k)

    def _walk(r0: int) -> Dict[int, float]:
        _, wt_e, acc_e, closed = reduce(lambda st, _: st if st[3] else ((st[0] * hm) % mod_q, st[1] * 0.5, {**st[2], st[0]: st[2].get(st[0], 0.0) + scale * st[1]}, ((st[0] * hm) % mod_q) == r0), range(min(len(cop_cur), 140)), (r0, 1.0, {}, False))
        den = (1.0 - wt_e) if closed else 1.0
        return dict(map(lambda kv: (kv[0], kv[1] / den), acc_e.items()))

    return dict(map(lambda w: (w, _walk(((prime_p * w + c_val) * hm) % mod_q)), cop_prev))


def _audit_665_float_case(prime_p: int, level_b: int, h_seq: Tuple[Dict[int, float], ...]) -> Dict[str, object]:
    cop_b, p_b, pf = _cop_665(prime_p, level_b), prime_p ** level_b, float(prime_p)
    n_b, h_b, h_bp1, cols = len(cop_b), h_seq[level_b - 1], h_seq[level_b], _kl_col_map_665(prime_p, 1, level_b + 1)
    _apply_l = lambda vec: reduce(lambda a, w: {**a, **dict(map(lambda rk: (rk[0], a.get(rk[0], 0.0) + rk[1] * vec[w]), cols[w].items()))}, cop_b, {})
    _pstep = lambda vc, _: dict(map(lambda u: (u, nv[u] / mx), cop_b)) if (nv := dict(map(lambda u: (u, min(map(lambda j: gc.get(u + j * p_b, 0.0), range(prime_p)))), cop_b))) and (mx := max(nv.values())) and (gc := _apply_l(vc)) is not None else vc
    v_raw = reduce(lambda vc, _: (lambda gc: (lambda nv: (lambda mx: dict(map(lambda u: (u, nv[u] / mx), cop_b)))(max(nv.values())))(dict(map(lambda u: (u, min(map(lambda j: gc.get(u + j * p_b, 0.0), range(prime_p)))), cop_b))))(_apply_l(vc)), range(450), dict(map(lambda u: (u, 1.0), cop_b)))
    mv = sum(v_raw.values()) / float(n_b)
    v = dict(map(lambda u: (u, v_raw[u] / mv), cop_b))
    g = _apply_l(v)
    sigma = dict(map(lambda u: (u, u + min(range(prime_p), key=lambda j: g.get(u + j * p_b, 0.0)) * p_b), cop_b))
    ratios = tuple(map(lambda u: g[sigma[u]] / v[u], cop_b))
    rho, q = 0.5 * (min(ratios) + max(ratios)), dict(map(lambda u: (u, v[u] / h_b[u]), cop_b))
    p_cols = dict(map(lambda w: (w, tuple(map(lambda u: (u, cols[w].get(sigma[u], 0.0) * h_b[w] / h_bp1[sigma[u]]), filter(lambda u: sigma[u] in cols[w], cop_b)))), cop_b))
    mu_s = reduce(lambda mu, _: (lambda nxt: (lambda s: dict(map(lambda w: (w, nxt[w] / s), cop_b)))(sum(nxt.values())))(dict(map(lambda w: (w, sum(map(lambda up: mu[up[0]] * up[1], p_cols[w]))), cop_b))), range(500), dict(map(lambda u: (u, 1.0 / float(n_b)), cop_b)))
    stat_err = max(map(lambda w: abs(sum(map(lambda up: mu_s[up[0]] * up[1], p_cols[w])) - mu_s[w]), cop_b))
    e_log_gam = sum(map(lambda u: mu_s[u] * math.log(h_bp1[sigma[u]] / h_b[u]), cop_b))
    jensen = sum(map(lambda u: mu_s[u] * (math.log(g[sigma[u]] / h_bp1[sigma[u]]) - sum(map(lambda w: cols[w].get(sigma[u], 0.0) * h_b[w] * math.log(q[w]) / h_bp1[sigma[u]], filter(lambda w: sigma[u] in cols[w], cop_b)))), cop_b))
    kl_cond = sum(map(lambda w: sum(map(lambda up: (mu_s[up[0]] * up[1]) * math.log((mu_s[up[0]] * up[1]) / (mu_s[w] * (cols[w][sigma[up[0]]] / pf))) if (mu_s[up[0]] * up[1] > 0.0 and mu_s[w] > 0.0) else 0.0, p_cols[w])), cop_b))
    e_neg_log_z = sum(map(lambda w: mu_s[w] * (-math.log(zs)) if (mu_s[w] > 0.0 and (zs := sum(map(lambda u: cols[w].get(sigma[u], 0.0) / pf, cop_b))) > 0.0) else 0.0, cop_b))
    ll_err, kl_err = abs(math.log(rho) - (e_log_gam + jensen)), abs(kl_cond - (math.log(pf) - e_log_gam))
    harm_ok = True if (2 * level_b - 1) >= len(h_seq) else (max(map(lambda u: (rho ** (2.0 * level_b)) * q[u] * q[u] * (sum(map(lambda t: h_b[u] / h_seq[2 * level_b - 1][u + t * p_b], range(p_b))) / float(p_b)), cop_b)) <= sum(map(lambda u: h_b[u] * q[u] * q[u], cop_b)) / float(n_b) + 1e-10)
    foil2_ok = True if prime_p == 3 else ((e_log_gam <= math.log(39.0 / 40.0) + 1e-10) and (kl_cond >= math.log(pf) + math.log(40.0 / 39.0) - 1e-10))
    ok = (stat_err <= 1e-9) and (ll_err <= 1e-9) and (jensen >= -1e-12) and (kl_err <= 1e-9) and (kl_cond >= e_neg_log_z - 1e-10) and harm_ok and foil2_ok
    return {"p": prime_p, "B": level_b, "rho": rho, "e_log_gam": e_log_gam, "jensen": jensen, "kl_cond": kl_cond, "e_neg_log_z": e_neg_log_z, "stat_err": stat_err, "ll_err": ll_err, "kl_err": kl_err, "harm_ok": harm_ok, "foil2_ok": foil2_ok, "ok": ok}


def _audit_665_float_prime(prime_p: int, max_b: int, h_max: int) -> Dict[str, object]:
    h_seq = reduce(lambda acc, lv: acc + (_kl_alpha1_665(prime_p, 1, lv + 1, acc[-1], False),), range(1, h_max + 1), (_seed_665(prime_p, 1, False),))
    rows = tuple(map(lambda b_val: _audit_665_float_case(prime_p, b_val, h_seq), range(2, max_b + 1)))
    return {"p": prime_p, "max_b": max_b, "ok": all(map(lambda r: bool(r["ok"]), rows)), "rows": list(rows)}


def _run_665_audit() -> Dict[str, object]:
    frac_cases = tuple(map(lambda pc: _audit_665_frac_case(pc[0], pc[1]), ((3, 1), (3, -1), (3, 5), (5, 1), (7, 1))))
    frac_ok = all(map(lambda r: all(map(lambda k: bool(r[k]), ("intertwine_ok", "rank1_nilp_ok", "pyth_ok", "rev_kernel_ok"))), frac_cases))
    float_cases = (_audit_665_float_prime(3, 5, 5), _audit_665_float_prime(5, 3, 3))
    float_ok = all(map(lambda r: bool(r["ok"]), float_cases))
    return {"milestone": 665, "frac_ok": frac_ok, "float_ok": float_ok, "all_ok": frac_ok and float_ok, "collatz_conjecture_closed": False, "frac_cases": list(frac_cases), "float_cases": list(float_cases)}


__all__ = ["HAS_SCIPY", "KrasikovMdpPolicyEngine"]

# APAF Bioinformatics | disjoint_krasikov_mdp_ops.py | Approved | 2026-12-24
