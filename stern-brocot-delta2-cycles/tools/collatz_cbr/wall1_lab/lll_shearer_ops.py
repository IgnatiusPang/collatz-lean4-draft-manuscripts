"""CRT dependency graph, exact Fraction asymmetric LLL slack, and Shearer polynomial ops.

Provides zero-loop, zero-recursion, Python 3.9.6-safe primitives for:
1. Exact CRT dependency graphs (`gcd(m_i, m_j) > 1`).
2. General asymmetric Moser-Tardos / Kolipaka-Szegedy LLL critical slack `lambda_lll`
   with exact `Fraction` witness verification (`lll_cert_viols == 0`).
3. Exact `Fraction` Shearer independence polynomial `I(G; -lambda * p)` and critical root
   `lambda_shearer` (plus `HAS_SYMPY`-guarded symbolic verification).
4. Empirical conditioned pairwise correlation / coprime-CRT deviation audits and true
   unstopped survival ratio `gamma_surv = P(bigcap ~E_i) / prod(1 - p_i)`.
5. Family 3A (conditioned dynamical mixed events) and Family 3B (prime-support-aggregated
   irredundant covering block events).
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, repeat
import math
from typing import Dict, List, Optional, Sequence, Tuple

try:
    import sympy as sp

    HAS_SYMPY = True
except ImportError:
    sp = None
    HAS_SYMPY = False

__all__ = (
    "HAS_SYMPY",
    "aggregate_cover_to_prime_support_blocks",
    "audit_empirical_event_correlations",
    "build_conditioned_mixed_events",
    "build_crt_dependency_graph",
    "compute_asymmetric_lll_slack",
    "compute_shearer_poly_fraction",
    "sympy_verify_shearer_identities",
)


def build_crt_dependency_graph(moduli: Sequence[int]) -> Dict[str, object]:
    """Construct exact CRT dependency bitmasks where `(i, j)` is an edge iff `gcd(m_i, m_j) > 1`."""
    n_v = len(moduli)
    masks: List[int] = [0] * n_v

    def _check_pair(_u: None, ij: Tuple[int, int]) -> None:
        i_v, j_v = ij
        if math.gcd(moduli[i_v], moduli[j_v]) > 1:
            masks[i_v] |= 1 << j_v
            masks[j_v] |= 1 << i_v
        return None

    reduce(_check_pair, combinations(range(n_v), 2), None)
    degrees = tuple(map(lambda m: bin(m).count("1"), masks))
    edge_cnt = sum(degrees) >> 1
    max_edges = (n_v * (n_v - 1)) >> 1
    return {
        "n_nodes": n_v,
        "adj_masks": tuple(masks),
        "degrees": degrees,
        "max_degree": max(degrees) if degrees else 0,
        "edge_count": edge_cnt,
        "edge_density": (edge_cnt / float(max_edges)) if max_edges > 0 else 0.0,
    }


def _lll_fixed_point_float(
    scaled_p: Sequence[float],
    adj_masks: Sequence[int],
    n_iters: int,
) -> Tuple[bool, Tuple[float, ...]]:
    n_v = len(scaled_p)
    if any(map(lambda p: p >= 1.0, scaled_p)):
        return (False, ())
    nbrs = tuple(
        map(lambda m: tuple(filter(lambda j: (m >> j) & 1, range(n_v))), adj_masks)
    )

    def _step(acc: Tuple[bool, Tuple[float, ...]], _i: int) -> Tuple[bool, Tuple[float, ...]]:
        ok, xs = acc
        if not ok:
            return acc

        def _upd(idx: int) -> float:
            denom = reduce(lambda d, j: d * (1.0 - xs[j]), nbrs[idx], 1.0)
            if denom <= 1e-15:
                return 2.0
            return scaled_p[idx] / denom

        nxt = tuple(map(_upd, range(n_v)))
        if any(map(lambda v: v >= 1.0 or not math.isfinite(v), nxt)):
            return (False, ())
        return (True, nxt)

    return reduce(_step, range(n_iters), (True, tuple(scaled_p)))


def _verify_lll_witness_exact(
    probs: Sequence[Fraction],
    adj_masks: Sequence[int],
    scale: Fraction,
    xs_float: Sequence[float],
) -> bool:
    n_v = len(probs)
    xs_f = tuple(map(lambda v: Fraction(min(max(v, 0.0), 0.999999999)).limit_denominator(10 ** 9), xs_float))
    if not all(map(lambda x: Fraction(0) <= x < Fraction(1), xs_f)):
        return False

    def _node_ok(idx: int) -> bool:
        mask = adj_masks[idx]
        prod_nbr = reduce(
            lambda acc, j: acc * (Fraction(1) - xs_f[j]) if ((mask >> j) & 1) else acc,
            range(n_v),
            Fraction(1),
        )
        return (scale * probs[idx]) <= (xs_f[idx] * prod_nbr)

    return all(map(_node_ok, range(n_v)))


def compute_asymmetric_lll_slack(
    probs: Sequence[Fraction],
    adj_masks: Sequence[int],
    n_iters: int = 120,
    bisection_steps: int = 32,
) -> Dict[str, object]:
    """Compute asymmetric LLL critical slack `lambda_lll` with exact `Fraction` witness check."""
    n_v = len(probs)
    if n_v == 0 or all(map(lambda p: p == 0, probs)):
        return {
            "lambda_lll": 1.0,
            "lll_holds_at_1": True,
            "symmetric_lll_ratio": 0.0,
            "lll_lower_bound_at_1": 1.0,
            "lll_cert_viols": 0,
        }
    p_flt = tuple(map(float, probs))
    max_p = max(p_flt)
    max_deg = max(map(lambda m: bin(m).count("1"), adj_masks))
    sym_ratio = math.e * max_p * float(max_deg + 1)

    hi_init = min(100.0, 1.0 / max_p) if max_p > 0.0 else 1.0

    def _feasible(sc: float) -> Tuple[bool, Tuple[float, ...]]:
        scaled = tuple(map(lambda p: sc * p, p_flt))
        ok, xs = _lll_fixed_point_float(scaled, adj_masks, n_iters)
        if not ok:
            return (False, ())
        # Check exact float inequality with tiny slack so non-converged boundary states reject cleanly.
        nbrs = tuple(map(lambda m: tuple(filter(lambda j: (m >> j) & 1, range(n_v))), adj_masks))
        ineq_ok = all(
            map(
                lambda i: scaled[i] <= xs[i] * reduce(lambda d, j: d * (1.0 - xs[j]), nbrs[i], 1.0) + 1e-15,
                range(n_v),
            )
        )
        return (ineq_ok, xs)

    def _bisect(lohi: Tuple[float, float], _i: int) -> Tuple[float, float]:
        lo, hi = lohi
        mid = 0.5 * (lo + hi)
        ok, _ = _feasible(mid)
        return (mid, hi) if ok else (lo, mid)

    lam_lo, _lam_hi = reduce(_bisect, range(bisection_steps), (0.0, hi_init))
    cert_viols = 0
    if lam_lo > 1e-6:
        cert_sc = Fraction(max(1, int(lam_lo * 990000.0)), 1000000)
        wit_sc = 0.998 * lam_lo
        ok_w, xs_w = _feasible(wit_sc)
        if ok_w:
            if not _verify_lll_witness_exact(probs, adj_masks, cert_sc, xs_w):
                cert_sc2 = Fraction(max(1, int(lam_lo * 950000.0)), 1000000)
                if not _verify_lll_witness_exact(probs, adj_masks, cert_sc2, xs_w):
                    cert_viols += 1
        else:
            cert_viols += 1

    wit_1 = min(lam_lo * 0.999, 1.005) if lam_lo > 1.001 else 1.0
    ok_1, xs_1 = _feasible(wit_1)
    lll_holds_1 = ok_1 and _verify_lll_witness_exact(probs, adj_masks, Fraction(1), xs_1)
    lb_1 = reduce(lambda acc, x: acc * (1.0 - x), xs_1, 1.0) if lll_holds_1 else 0.0
    return {
        "lambda_lll": lam_lo,
        "lll_holds_at_1": lll_holds_1,
        "symmetric_lll_ratio": sym_ratio,
        "lll_lower_bound_at_1": lb_1,
        "lll_cert_viols": cert_viols,
    }


def _eval_indep_poly(coeffs: Sequence[Fraction], lam: float) -> float:
    return reduce(
        lambda acc, kc: acc + ((-1.0) ** kc[0]) * float(kc[1]) * (lam ** kc[0]),
        enumerate(coeffs),
        0.0,
    )


def compute_shearer_poly_fraction(
    probs: Sequence[Fraction],
    adj_masks: Sequence[int],
    max_exact_n: int = 12,
) -> Dict[str, object]:
    """Compute exact `Fraction` Shearer polynomial `I(G; -lambda * p)` and critical root `lambda_Sh`."""
    n_v = len(probs)
    if n_v == 0:
        return {
            "exact_computed": True,
            "coeffs_exact": ("1/1",),
            "shearer_val_at_1": 1.0,
            "shearer_val_at_1_exact": "1/1",
            "lambda_shearer": 1.0,
            "shearer_holds_at_1": True,
        }
    if n_v > max_exact_n:
        return {
            "exact_computed": False,
            "coeffs_exact": (),
            "shearer_val_at_1": float("nan"),
            "shearer_val_at_1_exact": "SKIPPED_LARGE_N",
            "lambda_shearer": float("nan"),
            "shearer_holds_at_1": False,
        }

    # Zero-loop, zero-recursion DP over vertex order maintaining `indep_size_coeffs` keyed by `blocked_mask`.
    def _add_vertex_clean(states: Dict[int, List[Fraction]], v_idx: int) -> Dict[int, List[Fraction]]:
        pv = probs[v_idx]
        v_bit = 1 << v_idx
        keep_mask = ~((1 << (v_idx + 1)) - 1)
        v_block = (adj_masks[v_idx] | v_bit) & keep_mask
        next_states: Dict[int, List[Fraction]] = {}

        def _add_poly(dst_key: int, src_poly: Sequence[Fraction], mult: Optional[Fraction]) -> None:
            dst = next_states.get(dst_key)
            need = len(src_poly) + (1 if mult is not None else 0)
            if dst is None:
                dst = [Fraction(0)] * need
                next_states[dst_key] = dst
            elif len(dst) < need:
                dst.extend(repeat(Fraction(0), need - len(dst)))
            if mult is None:
                reduce(lambda _u, k: dst.__setitem__(k, dst[k] + src_poly[k]), range(len(src_poly)), None)
            else:
                reduce(lambda _u, k: dst.__setitem__(k + 1, dst[k + 1] + src_poly[k] * mult), range(len(src_poly)), None)

        def _branch(_u: None, kv: Tuple[int, List[Fraction]]) -> None:
            blk, poly = kv
            _add_poly(blk & keep_mask, poly, None)
            if pv != 0 and ((blk & v_bit) == 0):
                _add_poly((blk & keep_mask) | v_block, poly, pv)
            return None

        reduce(_branch, states.items(), None)
        return next_states

    final_map = reduce(_add_vertex_clean, range(n_v), {0: [Fraction(1)]})
    max_deg = max(map(len, final_map.values()))
    coeffs_mut: List[Fraction] = [Fraction(0)] * max_deg
    reduce(
        lambda _u, poly: reduce(lambda _u2, k: coeffs_mut.__setitem__(k, coeffs_mut[k] + poly[k]), range(len(poly)), None),
        final_map.values(),
        None,
    )
    coeffs = tuple(coeffs_mut)
    val_at_1 = reduce(
        lambda acc, kc: acc + ((-1 if (kc[0] & 1) else 1) * kc[1]),
        enumerate(coeffs),
        Fraction(0),
    )
    # Find smallest positive root of `I(G; -lambda * p)` by scanning then bisecting.
    max_p = max(map(float, probs))
    upper = min(100.0, 1.0 / max_p) if max_p > 0.0 else 1.0
    grid = tuple(map(lambda i: upper * (i / 200.0), range(1, 201)))
    first_neg = next(filter(lambda t: _eval_indep_poly(coeffs, t) <= 0.0, grid), None)
    if first_neg is None:
        lam_sh = upper
    else:
        lo_init = max(0.0, first_neg - upper / 200.0)

        def _bisect_sh(lohi: Tuple[float, float], _i: int) -> Tuple[float, float]:
            lo, hi = lohi
            mid = 0.5 * (lo + hi)
            return (mid, hi) if _eval_indep_poly(coeffs, mid) > 0.0 else (lo, mid)

        lam_sh, _ = reduce(_bisect_sh, range(32), (lo_init, first_neg))

    return {
        "exact_computed": True,
        "coeffs_exact": tuple(map(lambda c: f"{c.numerator}/{c.denominator}" if c.denominator <= 10 ** 9 else f"{float(c):.8g}", coeffs)),
        "shearer_val_at_1": float(val_at_1),
        "shearer_val_at_1_exact": f"{val_at_1.numerator}/{val_at_1.denominator}" if val_at_1.denominator <= 10 ** 9 else f"{float(val_at_1):.8g}",
        "lambda_shearer": lam_sh,
        "shearer_holds_at_1": bool(val_at_1 > 0 and lam_sh > 1.0),
    }


def sympy_verify_shearer_identities() -> Dict[str, object]:
    """Verify exact Shearer polynomials on clique, bipartite CRT, and Erdos covering controls."""
    viols = 0
    # 1. 3-node clique: I(K_3; -p) = 1 - p1 - p2 - p3.
    p_k3 = (Fraction(1, 5), Fraction(1, 6), Fraction(1, 7))
    g_k3 = build_crt_dependency_graph((2, 4, 6))
    s_k3 = compute_shearer_poly_fraction(p_k3, g_k3["adj_masks"])  # type: ignore[arg-type]
    exp_k3 = Fraction(1) - sum(p_k3, Fraction(0))
    if abs(float(s_k3["shearer_val_at_1"]) - float(exp_k3)) > 1e-12:
        viols += 1
    # 2. Bipartite K_{2,0}: two 2-power vs two 3-power events => (1 - p1 - p2)*(1 - p3 - p4).
    p_bp = (Fraction(1, 4), Fraction(1, 8), Fraction(1, 3), Fraction(1, 9))
    g_bp = build_crt_dependency_graph((2, 4, 3, 9))
    s_bp = compute_shearer_poly_fraction(p_bp, g_bp["adj_masks"])  # type: ignore[arg-type]
    exp_bp = (Fraction(1) - Fraction(3, 8)) * (Fraction(1) - Fraction(4, 9))
    if abs(float(s_bp["shearer_val_at_1"]) - float(exp_bp)) > 1e-12:
        viols += 1
    # 3. Erdos 5-class covering system {0 mod 2, 0 mod 3, 1 mod 4, 5 mod 6, 7 mod 12}.
    erdos_mods = (2, 3, 4, 6, 12)
    erdos_p = tuple(map(lambda m: Fraction(1, m), erdos_mods))
    g_er = build_crt_dependency_graph(erdos_mods)
    s_er = compute_shearer_poly_fraction(erdos_p, g_er["adj_masks"])  # type: ignore[arg-type]
    l_er = compute_asymmetric_lll_slack(erdos_p, g_er["adj_masks"])  # type: ignore[arg-type]
    if bool(l_er["lll_holds_at_1"]) or float(s_er["lambda_shearer"]) >= 1.0:
        viols += 1
    viols += int(l_er["lll_cert_viols"])

    sympy_ok = True
    if HAS_SYMPY and sp is not None:
        t_sym = sp.Symbol("t")
        poly_k3 = 1 - (sp.Rational(1, 5) + sp.Rational(1, 6) + sp.Rational(1, 7)) * t_sym
        root_k3 = float(sp.solve(poly_k3, t_sym)[0])
        if abs(root_k3 - float(s_k3["lambda_shearer"])) > 1e-6:
            sympy_ok = False
            viols += 1
    return {
        "has_sympy": HAS_SYMPY,
        "sympy_root_ok": sympy_ok,
        "clique_ok": abs(float(s_k3["shearer_val_at_1"]) - float(exp_k3)) <= 1e-12,
        "bipartite_crt_ok": abs(float(s_bp["shearer_val_at_1"]) - float(exp_bp)) <= 1e-12,
        "erdos_lambda_lll": l_er["lambda_lll"],
        "erdos_lambda_shearer": s_er["lambda_shearer"],
        "erdos_val_at_1": s_er["shearer_val_at_1"],
        "lll_cert_viols": l_er["lll_cert_viols"],
        "shearer_sound_viols": viols,
    }


def audit_empirical_event_correlations(
    samples: Sequence[int],
    events: Sequence[Tuple[int, int]],
) -> Dict[str, object]:
    """Compute exact `Fraction` marginals, pairwise CRT deviations, and unstopped survival ratio."""
    n_s = len(samples)
    n_e = len(events)
    if n_s == 0 or n_e == 0:
        return {
            "probs": (),
            "coprime_corr_max": 0.0,
            "pos_corr_frac": 0.0,
            "neg_corr_frac": 0.0,
            "p_surv_true": 1.0,
            "p_surv_indep": 1.0,
            "gamma_surv": 1.0,
            "shearer_sound_viols": 0,
        }
    hit_masks = tuple(
        map(
            lambda ev: reduce(
                lambda acc, ix: (acc | (1 << ix[0])) if (ix[1] % ev[1] == ev[0]) else acc,
                enumerate(samples),
                0,
            ),
            events,
        )
    )
    probs = tuple(map(lambda m: Fraction(bin(m).count("1"), n_s), hit_masks))
    all_hit = reduce(lambda a, b: a | b, hit_masks, 0)
    surv_cnt = n_s - bin(all_hit).count("1")
    p_surv_true = Fraction(surv_cnt, n_s)
    p_surv_indep = reduce(lambda acc, p: acc * (Fraction(1) - p), probs, Fraction(1))
    gamma_surv = (float(p_surv_true) / float(p_surv_indep)) if p_surv_indep > 0 else 0.0

    def _pair_stat(ij: Tuple[int, int]) -> Tuple[bool, float]:
        i_v, j_v = ij
        p_ij = Fraction(bin(hit_masks[i_v] & hit_masks[j_v]).count("1"), n_s)
        delta = float(p_ij - probs[i_v] * probs[j_v])
        cop = math.gcd(events[i_v][1], events[j_v][1]) == 1
        return (cop, delta)

    pair_stats = tuple(map(_pair_stat, combinations(range(n_e), 2)))
    cop_vals = tuple(map(lambda st: abs(st[1]), filter(lambda st: st[0], pair_stats)))
    n_pairs = len(pair_stats)
    pos_frac = (sum(map(lambda st: 1 if st[1] > 1e-12 else 0, pair_stats)) / float(n_pairs)) if n_pairs else 0.0
    neg_frac = (sum(map(lambda st: 1 if st[1] < -1e-12 else 0, pair_stats)) / float(n_pairs)) if n_pairs else 0.0
    return {
        "probs": probs,
        "coprime_corr_max": max(cop_vals) if cop_vals else 0.0,
        "pos_corr_frac": pos_frac,
        "neg_corr_frac": neg_frac,
        "p_surv_true": float(p_surv_true),
        "p_surv_indep": float(p_surv_indep),
        "gamma_surv": gamma_surv,
    }


def build_conditioned_mixed_events(
    a_val: int,
    c_val: int,
    p_val: int,
    samples: Sequence[int],
    back_coal_classes: Sequence[Tuple[int, int]],
    next_exit_classes: Sequence[Tuple[int, int]],
) -> Tuple[Tuple[int, int], ...]:
    """Build canonical Family 3A mixed `{2, 3, p}` event set (`<= 10` events for exact Shearer)."""
    ev_back = tuple(back_coal_classes[:3])
    # Prime-p: canonical `0 mod p` + most-populated non-zero residue class on `samples`.
    cnt_p = Counter(map(lambda x: x % p_val, samples))
    best_p_res = max(filter(lambda r: r != 0, range(p_val)), key=lambda r: (cnt_p.get(r, 0), -r))
    ev_p = ((0, p_val), (best_p_res, p_val))
    # Mixed 3p: canonical `0 mod 3p` + most-populated non-zero residue class on `samples`.
    mod_3p = a_val * p_val
    cnt_3p = Counter(map(lambda x: x % mod_3p, samples))
    best_3p_res = max(filter(lambda r: r != 0, range(mod_3p)), key=lambda r: (cnt_3p.get(r, 0), -r))
    ev_3p = ((0, mod_3p), (best_3p_res, mod_3p))
    # Dyadic exit events: up to 3 smallest-modulus distinct classes.
    seen_ex: List[Tuple[int, int]] = []
    seen_set: set = set()

    def _add_ex(_u: None, zt: Tuple[int, int]) -> None:
        if len(seen_ex) >= 3:
            return None
        z_v, t_v = zt
        mod_2 = 1 << t_v
        rm = (z_v % mod_2, mod_2)
        if rm not in seen_set:
            seen_set.add(rm)
            seen_ex.append(rm)
        return None

    reduce(_add_ex, next_exit_classes, None)
    # Include at least one canonical even event when `next_exit_classes` is empty (free depth).
    if not seen_ex and c_val % 2 != 0:
        seen_ex.append((0, 4))
    return tuple(dict.fromkeys(ev_back + ev_p + ev_3p + tuple(seen_ex)))


def aggregate_cover_to_prime_support_blocks(
    cover_classes: Sequence[Tuple[int, int]],
    a_exp: int,
    b_exp: int,
    p_val: int,
) -> Tuple[Tuple[Fraction, ...], Tuple[int, ...], int]:
    """Group irredundant covering classes by prime-support mask `(2, 3, p)` (`<= 7` super-events)."""
    mod_m = (1 << a_exp) * (3 ** b_exp) * p_val
    masks_by_sup: Dict[int, int] = {}

    def _add_cls(_u: None, rm: Tuple[int, int]) -> None:
        r_v, m_v = rm
        if m_v <= 1:
            return None
        sup = (1 if (m_v % 2) == 0 else 0) | (2 if (m_v % 3) == 0 else 0) | (4 if (m_v % p_val) == 0 else 0)
        if sup == 0:
            return None
        cnt = mod_m // m_v
        cls_bits = (((1 << (m_v * cnt)) - 1) // ((1 << m_v) - 1)) << r_v
        masks_by_sup[sup] = masks_by_sup.get(sup, 0) | cls_bits
        return None

    reduce(_add_cls, cover_classes, None)
    sups = tuple(sorted(masks_by_sup.keys()))
    probs = tuple(map(lambda s: Fraction(bin(masks_by_sup[s]).count("1"), mod_m), sups))
    n_s = len(sups)
    adj: List[int] = [0] * n_s
    reduce(
        lambda _u, ij: (
            (adj.__setitem__(ij[0], adj[ij[0]] | (1 << ij[1])), adj.__setitem__(ij[1], adj[ij[1]] | (1 << ij[0])))
            and None
        )
        if (sups[ij[0]] & sups[ij[1]]) != 0
        else None,
        combinations(range(n_s), 2),
        None,
    )
    return (probs, tuple(adj), n_s)


# APAF Bioinformatics | lll_shearer_ops.py | Approved | 2026-12-22
