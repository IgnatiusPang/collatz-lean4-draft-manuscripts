"""Exact lift-conserving Krasikov-Lagarias backward-tree LP asymptotic limit engine.

Zero-loop, Python 3.9.6-safe, HAS_SCIPY-guarded module extending `collatz-disjoint-set-lab`
to probe the true universal `k -> infty` limit of the two-vector `(lambda, mu)` dual LP
formalised at fixed `k = 5, 9` in `SeedInvariantBackwardTreeCore.lean`:

- States: `R_k = {r in [1, p^k - 1] : p nmid r}`, `|R_k| = (p - 1) * p^(k - 1)`.
- Dual variables: `lambda_{r_0} >= 0` (`r_0 in R_{k - 1}`), `mu_r >= 0` (`r in R_k`),
  with `a_r = lambda_{r mod p^(k - 1)} + mu_r` and
  `c_r = lambda_{r_0}` iff `2 * r == p * r_0 + c (mod p^k)`.
- Dual feasibility at exponent `alpha in (0, 1]`:
      a_r + eps <= 2^(-alpha) * a_{2r mod p^k} + (p / 2)^alpha * c_r   (forall r in R_k).
- Equivalent Farkas primal system (`d_r >= 0`, `sum d_r = 1`):
      d_{2r mod p^k} - 2^(-alpha) * d_r >= 0                           (forall r in R_k),
      sum_{r == r_0 (mod p^(k-1))} (d_r - 2^(-alpha) * d_{r / 2})
          >= (p / 2)^alpha * d_{m(r_0)}                                (forall r_0 in R_{k-1}).

Note: `HAS_SCIPY` guards `scipy.optimize.linprog(..., method="highs", options={"time_limit": 15.0})`
so system `/usr/bin/python3` stays clean while exact `Fraction` primal/dual certification
works purely in stdlib at small `k`.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer

try:
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix, csr_matrix

    HAS_SCIPY = True
except ImportError:  # pragma: no cover
    HAS_SCIPY = False


def _coprime_classes(prime_p: int, level_k: int) -> Tuple[int, ...]:
    mod_pk = prime_p ** level_k
    return tuple(filter(lambda r: r % prime_p != 0, range(1, mod_pk)))


def _inv2_mod_odd(mod_q: int) -> int:
    return (mod_q + 1) // 2


def build_kl_structure(
    prime_p: int,
    c_offset: int,
    level_k: int,
) -> Dict[str, object]:
    """Build pure-int indexing tables for the `(p, c, k)` lift-conserving KL LP."""
    if prime_p < 3 or prime_p % 2 == 0 or c_offset % prime_p == 0 or level_k < 2:
        raise ValueError("Require odd prime p >= 3, p nmid c, and level_k >= 2.")
    mod_pk = prime_p ** level_k
    mod_prev = prime_p ** (level_k - 1)
    inv2 = _inv2_mod_odd(mod_pk)
    states_k = _coprime_classes(prime_p, level_k)
    states_prev = _coprime_classes(prime_p, level_k - 1)
    idx_k = dict(zip(states_k, range(len(states_k))))
    idx_prev = dict(zip(states_prev, range(len(states_prev))))
    # Map r -> idx(2r mod p^k) and r -> idx(2^{-1} r mod p^k)
    mul2_idx = tuple(map(lambda r: idx_k[(2 * r) % mod_pk], states_k))
    inv2_idx = tuple(map(lambda r: idx_k[(r * inv2) % mod_pk], states_k))
    parent_idx = tuple(map(lambda r: idx_prev[r % mod_prev], states_k))
    # Odd child m(r_0) satisfying 2 * m(r_0) == p * r_0 + c (mod p^k)
    odd_child_res = tuple(
        map(lambda r0: ((prime_p * r0 + c_offset) * inv2) % mod_pk, states_prev)
    )
    odd_child_idx = tuple(map(lambda m: idx_k[m], odd_child_res))
    child_to_parent: Dict[int, int] = dict(zip(odd_child_idx, range(len(states_prev))))
    lifts_by_parent = tuple(
        map(
            lambda r0: tuple(map(lambda j: idx_k[r0 + j * mod_prev], range(prime_p))),
            states_prev,
        )
    )
    return {
        "prime_p": prime_p,
        "c_offset": c_offset,
        "level_k": level_k,
        "mod_pk": mod_pk,
        "mod_prev": mod_prev,
        "states_k": states_k,
        "states_prev": states_prev,
        "mul2_idx": mul2_idx,
        "inv2_idx": inv2_idx,
        "parent_idx": parent_idx,
        "odd_child_idx": odd_child_idx,
        "child_to_parent": child_to_parent,
        "lifts_by_parent": lifts_by_parent,
    }


def rational_pow_upper(base_num: int, base_den: int, p_num: int, q_den: int) -> Fraction:
    """Return a tight upper rational bound on `(base_num / base_den) ** (p_num / q_den)`."""
    val = (float(base_num) / float(base_den)) ** (float(p_num) / float(q_den))
    scale = 10 ** 12
    lo = max(0, int(math.ceil(val * scale)) - 2)

    def _bump(cur: int, _i: int) -> int:
        if (cur ** q_den) * (base_den ** p_num) >= (scale ** q_den) * (base_num ** p_num):
            return cur
        return cur + 1

    num = reduce(_bump, range(20), lo)
    return Fraction(num, scale)


def rational_pow_lower(base_num: int, base_den: int, p_num: int, q_den: int) -> Fraction:
    """Return a tight lower rational bound on `(base_num / base_den) ** (p_num / q_den)`."""
    val = (float(base_num) / float(base_den)) ** (float(p_num) / float(q_den))
    scale = 10 ** 12
    hi = int(math.floor(val * scale)) + 2

    def _drop(cur: int, _i: int) -> int:
        if cur <= 0 or (cur ** q_den) * (base_den ** p_num) <= (scale ** q_den) * (base_num ** p_num):
            return cur
        return cur - 1

    num = reduce(_drop, range(20), hi)
    return Fraction(num, scale)


def _scale_float_vector_to_frac(vec: Sequence[float], denom: int = 10 ** 9) -> Tuple[Fraction, ...]:
    return tuple(map(lambda x: Fraction(max(0, int(round(x * denom))), denom), vec))


def _certify_dual_fraction(
    st: Dict[str, object],
    lam_vec: Sequence[float],
    mu_vec: Sequence[float],
    alpha_num: int,
    alpha_den: int,
) -> Dict[str, object]:
    """Exact `Fraction` certification of the KL dual inequality at `alpha = alpha_num / alpha_den`."""
    prime_p = int(st["prime_p"])  # type: ignore[arg-type]
    n_k = len(st["states_k"])  # type: ignore[arg-type]
    mul2_idx: Tuple[int, ...] = st["mul2_idx"]  # type: ignore[assignment]
    parent_idx: Tuple[int, ...] = st["parent_idx"]  # type: ignore[assignment]
    child_to_parent: Dict[int, int] = st["child_to_parent"]  # type: ignore[assignment]
    lam_f = _scale_float_vector_to_frac(lam_vec, 10 ** 9)
    mu_f = _scale_float_vector_to_frac(mu_vec, 10 ** 9)
    w_even = rational_pow_lower(1, 2, alpha_num, alpha_den)
    w_odd = rational_pow_lower(prime_p, 2, alpha_num, alpha_den)
    a_f = tuple(map(lambda i: lam_f[parent_idx[i]] + mu_f[i], range(n_k)))

    def _row_slack(i: int) -> Fraction:
        c_i = lam_f[child_to_parent[i]] if i in child_to_parent else Fraction(0)
        return w_even * a_f[mul2_idx[i]] + w_odd * c_i - a_f[i]

    slacks = tuple(map(_row_slack, range(n_k)))
    min_slack = min(slacks)
    return {
        "certified": min_slack > 0,
        "alpha_frac": f"{alpha_num}/{alpha_den}",
        "min_slack_float": float(min_slack),
        "max_a_float": float(max(a_f)),
    }


def _certify_primal_fraction(
    st: Dict[str, object],
    d_vec: Sequence[float],
    alpha_num: int,
    alpha_den: int,
) -> Dict[str, object]:
    """Exact `Fraction` check of the KL Farkas primal witness `d >= 0` at `alpha_num / alpha_den`."""
    prime_p = int(st["prime_p"])  # type: ignore[arg-type]
    n_k = len(st["states_k"])  # type: ignore[arg-type]
    n_prev = len(st["states_prev"])  # type: ignore[arg-type]
    inv2_idx: Tuple[int, ...] = st["inv2_idx"]  # type: ignore[assignment]
    odd_child_idx: Tuple[int, ...] = st["odd_child_idx"]  # type: ignore[assignment]
    lifts_by_parent: Tuple[Tuple[int, ...], ...] = st["lifts_by_parent"]  # type: ignore[assignment]
    d_f = _scale_float_vector_to_frac(d_vec, 10 ** 9)
    total = sum(d_f, Fraction(0))
    w_even_hi = rational_pow_upper(1, 2, alpha_num, alpha_den)
    w_odd_hi = rational_pow_upper(prime_p, 2, alpha_num, alpha_den)
    even_slacks = tuple(map(lambda i: d_f[i] - w_even_hi * d_f[inv2_idx[i]], range(n_k)))
    # Note: for exact primal feasibility under rounding, allow upper slack with exact d >= 0.
    odd_slacks = tuple(
        map(
            lambda p_i: sum(
                map(lambda r_i: d_f[r_i] - w_even_hi * d_f[inv2_idx[r_i]], lifts_by_parent[p_i]),
                Fraction(0),
            )
            - w_odd_hi * d_f[odd_child_idx[p_i]],
            range(n_prev),
        )
    )
    min_even = min(even_slacks)
    min_odd = min(odd_slacks)
    return {
        "certified": (total > 0) and (min_even >= 0) and (min_odd >= 0),
        "alpha_frac": f"{alpha_num}/{alpha_den}",
        "min_even_slack_float": float(min_even),
        "min_odd_slack_float": float(min_odd),
        "support_size": sum(map(lambda x: 1 if x > 0 else 0, d_f)),
    }


def _solve_primal_feasibility_scipy(
    st: Dict[str, object],
    alpha: float,
    time_limit: float = 15.0,
) -> Dict[str, object]:
    """Solve Farkas primal feasibility (`d >= 0, sum d = 1`) at exponent `alpha` via HiGHS."""
    prime_p = int(st["prime_p"])  # type: ignore[arg-type]
    n_k = len(st["states_k"])  # type: ignore[arg-type]
    n_prev = len(st["states_prev"])  # type: ignore[arg-type]
    inv2_idx: Tuple[int, ...] = st["inv2_idx"]  # type: ignore[assignment]
    odd_child_idx: Tuple[int, ...] = st["odd_child_idx"]  # type: ignore[assignment]
    lifts_by_parent: Tuple[Tuple[int, ...], ...] = st["lifts_by_parent"]  # type: ignore[assignment]
    w_even = 2.0 ** (-alpha)
    w_odd = (float(prime_p) / 2.0) ** alpha

    # Variables: d[0..n_k-1] >= 0, slack s >= 0 (minimise -s; feasible iff max s >= 0).
    # Inequality A_ub @ x <= 0:
    # (1) even rows i=0..n_k-1: w_even * d[inv2[i]] - d[i] + s <= 0
    # (2) odd rows p_i=0..n_prev-1: w_odd * d[m(p_i)] - sum_{r in lift(p_i)} (d[r] - w_even*d[inv2[r]]) + s <= 0
    s_col = n_k
    e_rows = np.arange(n_k, dtype=np.int32)
    e_inv = np.asarray(inv2_idx, dtype=np.int32)
    # Build even rows in COO
    rows_e = np.concatenate((e_rows, e_rows, e_rows))
    cols_e = np.concatenate((e_rows, e_inv, np.full(n_k, s_col, dtype=np.int32)))
    vals_e = np.concatenate((
        np.full(n_k, -1.0, dtype=np.float64),
        np.full(n_k, w_even, dtype=np.float64),
        np.ones(n_k, dtype=np.float64),
    ))

    # Build odd rows: each lift r contributes -1 at r and +w_even at inv2[r]
    def _odd_triples(p_i: int) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[float, ...]]:
        row_id = n_k + p_i
        lifts = lifts_by_parent[p_i]
        m_idx = odd_child_idx[p_i]
        rs = (row_id,) * (2 * len(lifts) + 2)
        cs = lifts + tuple(map(lambda r_i: inv2_idx[r_i], lifts)) + (m_idx, s_col)
        vs = ((-1.0,) * len(lifts)) + ((w_even,) * len(lifts)) + (w_odd, 1.0)
        return (rs, cs, vs)

    triples = tuple(map(_odd_triples, range(n_prev)))
    rows_o = np.asarray(reduce(lambda a, t: a + t[0], triples, ()), dtype=np.int32)
    cols_o = np.asarray(reduce(lambda a, t: a + t[1], triples, ()), dtype=np.int32)
    vals_o = np.asarray(reduce(lambda a, t: a + t[2], triples, ()), dtype=np.float64)

    a_ub = csc_matrix(
        (np.concatenate((vals_e, vals_o)), (np.concatenate((rows_e, rows_o)), np.concatenate((cols_e, cols_o)))),
        shape=(n_k + n_prev, n_k + 1),
    )
    b_ub = np.zeros(n_k + n_prev, dtype=np.float64)
    a_eq = csr_matrix(
        (np.ones(n_k, dtype=np.float64), (np.zeros(n_k, dtype=np.int32), np.arange(n_k, dtype=np.int32))),
        shape=(1, n_k + 1),
    )
    b_eq = np.array([1.0], dtype=np.float64)
    c_obj = np.zeros(n_k + 1, dtype=np.float64)
    c_obj[s_col] = -1.0
    bounds = tuple(map(lambda i: (0.0, None) if i < n_k else (-1.0, 1.0), range(n_k + 1)))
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
        return {"ok": False, "status": int(res.status), "feasible": False, "slack": -1.0}
    slack = float(res.x[s_col])
    d_sol = tuple(map(float, res.x[:n_k]))
    return {
        "ok": True,
        "status": int(res.status),
        "feasible": slack >= -1e-11,
        "slack": slack,
        "d_sol": d_sol,
    }


def solve_dual_scipy(
    st: Dict[str, object],
    alpha: float,
    time_limit: float = 15.0,
) -> Dict[str, object]:
    """Solve the `(lambda, mu)` dual LP maximising uniform row slack `eps` at exponent `alpha`."""
    prime_p = int(st["prime_p"])  # type: ignore[arg-type]
    n_k = len(st["states_k"])  # type: ignore[arg-type]
    n_prev = len(st["states_prev"])  # type: ignore[arg-type]
    mul2_idx: Tuple[int, ...] = st["mul2_idx"]  # type: ignore[assignment]
    parent_idx: Tuple[int, ...] = st["parent_idx"]  # type: ignore[assignment]
    child_to_parent: Dict[int, int] = st["child_to_parent"]  # type: ignore[assignment]
    w_even = 2.0 ** (-alpha)
    w_odd = (float(prime_p) / 2.0) ** alpha

    # Variables: [lam_0..lam_{n_prev-1}, mu_0..mu_{n_k-1}, eps]
    mu_off = n_prev
    eps_col = n_prev + n_k
    n_vars = eps_col + 1

    def _row_entries(i: int) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[float, ...]]:
        p_i = parent_idx[i]
        m2 = mul2_idx[i]
        p_m2 = parent_idx[m2]
        entries: Dict[int, float] = {
            p_i: 1.0,
            mu_off + i: 1.0,
            eps_col: 1.0,
        }
        entries[p_m2] = entries.get(p_m2, 0.0) - w_even
        entries[mu_off + m2] = entries.get(mu_off + m2, 0.0) - w_even
        if i in child_to_parent:
            pc = child_to_parent[i]
            entries[pc] = entries.get(pc, 0.0) - w_odd
        # Normalisation row added separately via a_i <= 1
        cs = tuple(entries.keys())
        vs = tuple(entries.values())
        return ((i,) * len(cs), cs, vs)

    triples = tuple(map(_row_entries, range(n_k)))
    r1 = reduce(lambda a, t: a + t[0], triples, ())
    c1 = reduce(lambda a, t: a + t[1], triples, ())
    v1 = reduce(lambda a, t: a + t[2], triples, ())
    # Normalisation: lam_{parent[i]} + mu_i <= 1 for all i
    r2 = reduce(lambda a, i: a + (n_k + i, n_k + i), range(n_k), ())
    c2 = reduce(lambda a, i: a + (parent_idx[i], mu_off + i), range(n_k), ())
    v2 = (1.0,) * (2 * n_k)
    a_ub = csc_matrix(
        (np.asarray(v1 + v2, dtype=np.float64), (np.asarray(r1 + r2, dtype=np.int32), np.asarray(c1 + c2, dtype=np.int32))),
        shape=(2 * n_k, n_vars),
    )
    b_ub = np.concatenate((np.zeros(n_k, dtype=np.float64), np.ones(n_k, dtype=np.float64)))
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[eps_col] = -1.0
    bounds = tuple(map(lambda j: (0.0, 1.0) if j < eps_col else (-1.0, 1.0), range(n_vars)))
    res = linprog(
        c_obj,
        A_ub=a_ub,
        b_ub=b_ub,
        bounds=bounds,
        method="highs",
        options={"time_limit": time_limit, "presolve": True},
    )
    if res.status != 0 or res.x is None:
        return {"ok": False, "status": int(res.status), "feasible": False, "eps": -1.0}
    lam_sol = tuple(map(float, res.x[:n_prev]))
    mu_sol = tuple(map(float, res.x[mu_off:eps_col]))
    eps = float(res.x[eps_col])
    return {
        "ok": True,
        "status": int(res.status),
        "feasible": eps > 1e-12,
        "eps": eps,
        "lam_sol": lam_sol,
        "mu_sol": mu_sol,
    }


def bisect_kl_alpha(
    st: Dict[str, object],
    iters: int = 26,
    time_limit: float = 15.0,
) -> Tuple[float, float, Dict[str, object]]:
    """Bisect the exact threshold `alpha_KL(p, c, k)` in `[0.05, 1.0]`."""

    def _step(acc: Tuple[float, float, Dict[str, object]], _i: int) -> Tuple[float, float, Dict[str, object]]:
        lo, hi, last_p = acc
        mid = 0.5 * (lo + hi)
        sol = _solve_primal_feasibility_scipy(st, mid, time_limit=time_limit)
        if not sol["ok"]:
            return (lo, hi, last_p)
        if sol["feasible"]:
            # Primal feasible => dual infeasible => true threshold <= mid
            return (lo, mid, sol)
        return (mid, hi, last_p)

    return reduce(_step, range(iters), (0.05, 1.0, {}))


def _summarize_starvation_classes(
    states_k: Tuple[int, ...],
    d_vec: Sequence[float],
    mod_q: int,
) -> List[Dict[str, object]]:
    active = tuple(filter(lambda idv: idv[1] > 1e-10, enumerate(d_vec)))
    buckets: Dict[int, float] = reduce(
        lambda tbl, idv: {**tbl, states_k[idv[0]] % mod_q: tbl.get(states_k[idv[0]] % mod_q, 0.0) + idv[1]},
        active,
        {},
    )
    ranked = sorted(buckets.items(), key=lambda kv: (-kv[1], kv[0]))
    return list(map(lambda kv: {"res": int(kv[0]), "mass": round(float(kv[1]), 6)}, ranked[:6]))


class KrasikovLagariasAsymptoticLpEngine(BaseDomainAnalyzer):
    """Exact lift-conserving Krasikov-Lagarias LP asymptotic analyser (`p = 3` and `5x + 1`)."""

    @property
    def domain_name(self) -> str:
        return "krasikov_lagarias_asymptotic_lp"

    def solve_level(
        self,
        prime_p: int = 3,
        c_offset: int = 1,
        level_k: int = 5,
        certify_frac: bool = True,
        time_limit: float = 15.0,
    ) -> Dict[str, object]:
        st = build_kl_structure(prime_p, c_offset, level_k)
        states_k: Tuple[int, ...] = st["states_k"]  # type: ignore[assignment]
        parent_idx: Tuple[int, ...] = st["parent_idx"]  # type: ignore[assignment]
        if not HAS_SCIPY:
            return {
                "prime_p": prime_p,
                "c_offset": c_offset,
                "level_k": level_k,
                "n_states": len(states_k),
                "has_scipy": False,
                "ok": True,
            }
        lo, hi, prim_hi = bisect_kl_alpha(st, iters=26, time_limit=time_limit)
        alpha_est = 0.5 * (lo + hi)
        d_sol: Tuple[float, ...] = prim_hi.get("d_sol", ())  # type: ignore[assignment]
        supp_size = sum(map(lambda x: 1 if x > 1e-10 else 0, d_sol))
        dual_lo = solve_dual_scipy(st, max(0.05, lo - 1e-4), time_limit=time_limit) if certify_frac else {}
        a_sol: Tuple[float, ...] = ()
        if dual_lo.get("ok"):
            lam_s: Tuple[float, ...] = dual_lo["lam_sol"]  # type: ignore[assignment]
            mu_s: Tuple[float, ...] = dual_lo["mu_sol"]  # type: ignore[assignment]
            a_sol = tuple(map(lambda i: lam_s[parent_idx[i]] + mu_s[i], range(len(states_k))))
        min_a = min(a_sol) if a_sol else 0.0
        max_a = max(a_sol) if a_sol else 0.0
        dual_cert: Dict[str, object] = {}
        primal_cert: Dict[str, object] = {}
        lo_num = max(1, int(math.floor((lo - 2e-3) * 10000)))
        hi_num = min(10000, int(math.ceil((hi + 2e-3) * 10000)))
        dual_cert_sol = (
            solve_dual_scipy(st, lo_num / 10000.0, time_limit=time_limit)
            if (certify_frac and len(states_k) <= 486)
            else {}
        )
        if certify_frac and len(states_k) <= 486:
            if dual_cert_sol.get("feasible"):
                dual_cert = _certify_dual_fraction(
                    st, dual_cert_sol["lam_sol"], dual_cert_sol["mu_sol"], lo_num, 10000  # type: ignore[arg-type]
                )
            prim_cert_sol = _solve_primal_feasibility_scipy(st, hi_num / 10000.0, time_limit=time_limit)
            if prim_cert_sol.get("feasible"):
                primal_cert = _certify_primal_fraction(
                    st, prim_cert_sol["d_sol"], hi_num, 10000  # type: ignore[arg-type]
                )
        row: Dict[str, object] = {
            "prime_p": prime_p,
            "c_offset": c_offset,
            "level_k": level_k,
            "n_states": len(states_k),
            "alpha_lo": round(lo, 6),
            "alpha_hi": round(hi, 6),
            "alpha_est": round(alpha_est, 6),
            "one_minus_alpha": round(1.0 - alpha_est, 6),
            "k_times_gap": round(float(level_k) * (1.0 - alpha_est), 6),
            "support_size": supp_size,
            "support_frac": round(float(supp_size) / float(len(states_k)), 6),
            "dual_max_over_min": round(max_a / min_a, 3) if min_a > 1e-12 else None,
            "top_mod9": _summarize_starvation_classes(states_k, d_sol, 9) if (prime_p == 3 and d_sol) else [],
            "top_mod27": _summarize_starvation_classes(states_k, d_sol, 27) if (prime_p == 3 and level_k >= 3 and d_sol) else [],
            "dual_cert": dual_cert,
            "primal_cert": primal_cert,
            "has_scipy": True,
            "ok": True,
        }
        return row

    def run_asymptotic_audit(self, max_k: int = 7, time_limit: float = 15.0) -> Dict[str, object]:
        """Run full asymptotic KL audit (`3x+1` `k=2..max_k`, odd-`c`, and `5x+1` Foil-2 cap)."""
        cap_k = max(2, min(9, int(max_k)))
        p3_rows = list(
            map(
                lambda k: self.solve_level(3, 1, k, certify_frac=(k <= 6), time_limit=time_limit),
                range(2, cap_k + 1),
            )
        )
        p3_neg = self.solve_level(3, -1, min(cap_k, 5), certify_frac=True, time_limit=time_limit)
        p3_c5 = self.solve_level(3, 5, min(cap_k, 5), certify_frac=True, time_limit=time_limit)
        p5_max = min(5, max(2, cap_k - 2))
        p5_rows = list(
            map(
                lambda k: self.solve_level(5, 1, k, certify_frac=(k <= 4), time_limit=time_limit),
                range(2, p5_max + 1),
            )
        )
        if not HAS_SCIPY:
            return {
                "verdict": "SKIPPED_NO_SCIPY",
                "has_scipy": False,
                "p3_rows": p3_rows,
                "p5_rows": p5_rows,
            }
        odd_c_ok = (
            abs(float(p3_neg["alpha_est"]) - float(p3_rows[min(cap_k, 5) - 2]["alpha_est"])) < 2e-4
            and abs(float(p3_c5["alpha_est"]) - float(p3_rows[min(cap_k, 5) - 2]["alpha_est"])) < 2e-4
        )
        p5_cap_ok = all(map(lambda r: float(r["alpha_est"]) <= 0.6515, p5_rows))
        k5_ok = (len(p3_rows) < 4) or (float(p3_rows[3]["alpha_est"]) >= 0.73)
        # Fit log(1 - alpha) vs log(k) across k >= 3
        fit_pts = tuple(filter(lambda r: int(r["level_k"]) >= 3 and float(r["one_minus_alpha"]) > 0.0, p3_rows))
        slope_log_gap: Optional[float] = None
        if len(fit_pts) >= 2:
            xs = tuple(map(lambda r: math.log(float(r["level_k"])), fit_pts))
            ys = tuple(map(lambda r: math.log(float(r["one_minus_alpha"])), fit_pts))
            mx = sum(xs) / float(len(xs))
            my = sum(ys) / float(len(ys))
            num = sum(map(lambda xy: (xy[0] - mx) * (xy[1] - my), zip(xs, ys)))
            den = sum(map(lambda x: (x - mx) ** 2, xs))
            slope_log_gap = round(num / den, 4) if den > 0 else None
        # Check alpha = 1 exact stationary check at k = 2, 3
        alpha1_k3 = _solve_primal_feasibility_scipy(build_kl_structure(3, 1, 3), 1.0, time_limit=time_limit)
        return {
            "verdict": "KL_ASYMPTOTIC_AUDIT_OK" if (odd_c_ok and p5_cap_ok and k5_ok) else "CHECK_FAIL",
            "has_scipy": True,
            "max_k": cap_k,
            "odd_c_invariance_ok": odd_c_ok,
            "foil2_5x1_capped_ok": p5_cap_ok,
            "k5_ge_073_ok": k5_ok,
            "log_gap_vs_log_k_slope": slope_log_gap,
            "alpha1_k3_primal_feasible": bool(alpha1_k3.get("feasible", False)),
            "p3_rows": p3_rows,
            "p3_neg_check": p3_neg,
            "p3_c5_check": p3_c5,
            "p5_rows": p5_rows,
        }


__all__ = ["HAS_SCIPY", "KrasikovLagariasAsymptoticLpEngine"]

# APAF Bioinformatics | disjoint_krasikov_lp_ops.py | Approved | 2026-12-24
