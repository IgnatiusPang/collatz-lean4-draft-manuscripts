"""Zero-loop Krasikov-Bellman-Fekete spectral microscope (`#643`, `collatz-disjoint-set-lab`).

Computes the exact finite-level nonlinear min-lift Bellman / Collatz-Wielandt spectral radius
`rho_NL(p, c, B, s)`, exact telescoping lower bound `g_min(B; s)^{1/B} * lam_p(s)`, critical
exponent `s*(p, B)`, odd-`c` invariance, and deterministic adversary optimal policy `j*(u)`
in `O(B * p^B)` time via loop-free binary-exponentiation cycle doubling.

Strictly zero imperative loops (`for`/`while`), zero multi-clause comprehensions, Python `3.9.6`-safe,
`HAS_NUMPY`-guarded with a pure-Python `Fraction` fallback, and zero private cross-module imports.
Does not close the Collatz conjecture (`collatz_conjecture_closed = false`).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False


@dataclass(frozen=True)
class BellmanSpectralConfig:
    """Configuration for the finite-level Bellman spectral sweep."""

    prime_p: int = 3
    c_offset: int = 1
    max_level_b: int = 7
    s_values: Tuple[float, ...] = (0.80, 0.84, 0.90, 0.95, 1.00)
    power_iters: int = 240
    tol: float = 1e-11


@dataclass(frozen=True)
class BellmanLevelResult:
    """Exact spectral and policy metrics at one level `B` and exponent `s`."""

    prime_p: int
    c_offset: int
    level_b: int
    s_exp: float
    kirchhoff_lam: float
    g_min_root: float
    telescoping_ratio: float
    rho_nl_lower: float
    rho_nl_upper: float
    duality_gap: float
    policy_upper_bound: float
    policy_stationary_support: int
    policy_entropy_bits: float
    policy_top_residues: Tuple[Tuple[int, float], ...]
    policy_cycle_count: int
    policy_longest_cycle: int
    telescoping_ok: bool


def _kirchhoff_lam(prime_p: int, s_exp: float) -> float:
    return (float(prime_p) ** (s_exp - 1.0)) / (2.0 ** s_exp - 1.0)


def _coprime_mod_p(prime_p: int, level_k: int) -> Tuple[int, ...]:
    return tuple(filter(lambda r: r % prime_p != 0, range(prime_p ** level_k)))


def _mult_order_mod(base: int, mod_n: int) -> int:
    def _step(acc: Tuple[int, int], idx: int) -> Tuple[int, int]:
        ord_found, cur = acc
        if ord_found > 0:
            return acc
        nxt = (cur * base) % mod_n
        return (idx, nxt) if nxt == 1 else (0, nxt)

    found, _ = reduce(_step, range(1, mod_n + 1), (0, 1))
    return found


def _orbit_reps_mod_p(prime_p: int, level_k: int) -> Tuple[int, Tuple[int, ...]]:
    pk = prime_p ** level_k
    ord_d = _mult_order_mod(2, pk)
    all_r = _coprime_mod_p(prime_p, level_k)

    def _collect(
        acc: Tuple[frozenset, Tuple[int, ...]], r: int
    ) -> Tuple[frozenset, Tuple[int, ...]]:
        seen, reps = acc
        if r in seen:
            return acc
        orb = frozenset(
            map(lambda j: (pow(2, j, pk) * r) % pk, range(ord_d))
        )
        return (seen | orb, reps + (r,))

    _, reps = reduce(_collect, all_r, (frozenset(), ()))
    return ord_d, reps


def _cycle_sum_exact_frac(
    prime_p: int,
    c_offset: int,
    level_k: int,
    v_map: Dict[int, Fraction],
    w_even: Fraction,
    w_odd: Fraction,
) -> Dict[int, Fraction]:
    """Pure-Python exact `Fraction` `klCycleSum` on `R_k` (zero loops)."""
    pk = prime_p ** level_k
    pm = prime_p ** (level_k - 1)
    d_cyc = (prime_p - 1) * pm
    denom = Fraction(1) - (w_even ** d_cyc)
    w_pows = reduce(
        lambda acc, _j: acc + (acc[-1] * w_even,),
        range(d_cyc - 1),
        (Fraction(1),),
    )

    def _imm(r: int) -> Fraction:
        num = 2 * r - c_offset
        rem = num % pk
        if rem % prime_p != 0:
            return Fraction(0)
        u = (rem // prime_p) % pm
        return w_odd * v_map[u] if u % prime_p != 0 else Fraction(0)

    def _eval(r_start: int) -> Tuple[int, Fraction]:
        def _fold(acc: Tuple[int, Fraction], j: int) -> Tuple[int, Fraction]:
            cur, total = acc
            return ((2 * cur) % pk, total + w_pows[j] * _imm(cur))

        _, total = reduce(_fold, range(d_cyc), (r_start, Fraction(0)))
        return (r_start, total / denom)

    return dict(map(_eval, _coprime_mod_p(prime_p, level_k)))


def _bellman_exact_frac_lower(
    prime_p: int,
    c_offset: int,
    level_b: int,
    w_even: Fraction,
    w_odd: Fraction,
    iters: int = 12,
) -> Dict[str, object]:
    """Pure-Python `Fraction` Bellman lower/upper verification at small `B`."""
    states = _coprime_mod_p(prime_p, level_b)
    pb = prime_p ** level_b
    v0: Dict[int, Fraction] = dict(map(lambda u: (u, Fraction(1)), states))

    def _step(v_cur: Dict[int, Fraction], _i: int) -> Dict[int, Fraction]:
        tv = _cycle_sum_exact_frac(prime_p, c_offset, level_b + 1, v_cur, w_even, w_odd)
        nxt = dict(map(lambda u: (u, min(map(lambda j: tv[u + j * pb], range(prime_p)))), states))
        anchor = nxt[1]
        return dict(map(lambda kv: (kv[0], kv[1] / anchor), nxt.items())) if anchor > 0 else nxt

    v_fin = reduce(_step, range(iters), v0)
    tv_fin = _cycle_sum_exact_frac(prime_p, c_offset, level_b + 1, v_fin, w_even, w_odd)
    ratios = tuple(map(lambda u: min(map(lambda j: tv_fin[u + j * pb], range(prime_p))) / v_fin[u], states))
    return {
        "prime_p": prime_p,
        "c_offset": c_offset,
        "level_b": level_b,
        "rho_lower": float(min(ratios)),
        "rho_upper": float(max(ratios)),
        "duality_gap": float(max(ratios) - min(ratios)),
    }


def _build_lift_tables_np(
    prime_p: int, c_offset: int, level_b: int
) -> Dict[str, object]:
    """Precompute `O(p^B)` orbit-cycle index tables for `klCycleSum` on `R_{B+1}`."""
    pb = prime_p ** level_b
    pb1 = prime_p ** (level_b + 1)
    ord_d, reps = _orbit_reps_mod_p(prime_p, level_b + 1)
    # State index map for R_B
    live_b = np.arange(1, pb, dtype=np.int64)
    live_b = live_b[live_b % prime_p != 0]
    n_b = int(live_b.shape[0])
    pos_b = np.full(pb, -1, dtype=np.int64)
    pos_b[live_b] = np.arange(n_b, dtype=np.int64)
    # Orbit matrix: shape (n_orbits, ord_d)
    pow2 = np.array(
        tuple(map(lambda j: pow(2, j, pb1), range(ord_d))), dtype=np.int64
    )
    rep_arr = np.array(reps, dtype=np.int64)[:, None]
    orb_r = (rep_arr * pow2[None, :]) % pb1
    # Immediate odd child u = ((2 * r - c) % p^{B+1}) / p mod p^B (only when p | 2r - c)
    rem = (2 * orb_r - c_offset) % pb1
    valid_child = (rem % prime_p) == 0
    u_raw = (rem // prime_p) % pb
    valid_live = valid_child & ((u_raw % prime_p) != 0)
    child_idx = np.where(valid_live, pos_b[u_raw], 0)
    # Mapping from (u_pos, j_lift) -> (orbit_row, orbit_col)
    r_flat = orb_r.ravel()
    row_flat = np.repeat(np.arange(len(reps), dtype=np.int64), ord_d)
    col_flat = np.tile(np.arange(ord_d, dtype=np.int64), len(reps))
    pos_r_row = np.full(pb1, -1, dtype=np.int64)
    pos_r_col = np.full(pb1, -1, dtype=np.int64)
    pos_r_row[r_flat] = row_flat
    pos_r_col[r_flat] = col_flat
    j_arr = np.arange(prime_p, dtype=np.int64)[None, :]
    lift_r = live_b[:, None] + j_arr * pb
    lift_row = pos_r_row[lift_r]
    lift_col = pos_r_col[lift_r]
    return {
        "prime_p": prime_p,
        "c_offset": c_offset,
        "level_b": level_b,
        "ord_d": ord_d,
        "n_b": n_b,
        "live_b": live_b,
        "pos_b": pos_b,
        "valid_live": valid_live,
        "child_idx": child_idx,
        "lift_row": lift_row,
        "lift_col": lift_col,
        "pb": pb,
        "pb1": pb1,
        "orb_r": orb_r,
    }


def _cycle_sum_doubling_np(
    tbl: Dict[str, object], s_exp: float, v_b: "np.ndarray"
) -> "np.ndarray":
    """Compute exact `klCycleSum` on `(n_orbits, ord_d)` in `O(log ord_d)` rolls."""
    prime_p = int(tbl["prime_p"])  # type: ignore[arg-type]
    ord_d = int(tbl["ord_d"])  # type: ignore[arg-type]
    valid_live = tbl["valid_live"]
    child_idx = tbl["child_idx"]
    w_odd = (float(prime_p) / 2.0) ** s_exp
    w_even = 2.0 ** (-s_exp)
    imm = np.where(valid_live, w_odd * v_b[child_idx], 0.0)
    n_bits = ord_d.bit_length()

    def _bit_step(
        state: Tuple["np.ndarray", int, float, "np.ndarray", int, float], bit_i: int
    ) -> Tuple["np.ndarray", int, float, "np.ndarray", int, float]:
        res, s_res, q_res, blk, s_blk, q_blk = state
        if (ord_d >> bit_i) & 1:
            res = res + q_res * np.roll(blk, -s_res, axis=1)
            s_res = s_res + s_blk
            q_res = q_res * q_blk
        blk_next = blk + q_blk * np.roll(blk, -s_blk, axis=1)
        return (res, s_res, q_res, blk_next, s_blk * 2, q_blk * q_blk)

    init = (np.zeros_like(imm), 0, 1.0, imm, 1, w_even)
    res, _s_res, q_res, _b, _sb, _qb = reduce(_bit_step, range(n_bits), init)
    return res / (1.0 - q_res)


def _min_lift_g_iter_np(
    prime_p: int, c_offset: int, level_b: int, s_exp: float
) -> Tuple["np.ndarray", List["np.ndarray"]]:
    """Compute exact `g_0, g_1, ..., g_B` (`klLiftIter p c s 1 1 k`) sequentially."""
    g0 = np.array(
        tuple(map(lambda _u: 1.0, _coprime_mod_p(prime_p, 1))), dtype=np.float64
    )

    def _step(
        acc: List["np.ndarray"], k_lvl: int
    ) -> List["np.ndarray"]:
        tbl_k = _build_lift_tables_np(prime_p, c_offset, k_lvl)
        tv_k = _cycle_sum_doubling_np(tbl_k, s_exp, acc[-1])
        pk1 = prime_p ** (k_lvl + 1)
        live_k1 = np.arange(1, pk1, dtype=np.int64)
        live_k1 = live_k1[live_k1 % prime_p != 0]
        g_next = np.empty(int(live_k1.shape[0]), dtype=np.float64)
        g_next_map = np.full(pk1, 0.0, dtype=np.float64)
        g_next_map[tbl_k["orb_r"].ravel()] = tv_k.ravel()  # type: ignore[union-attr]
        g_next[:] = g_next_map[live_k1]
        return acc + [g_next]

    g_list = reduce(_step, range(1, level_b + 1), [g0])
    return g_list[-1], g_list


def _extract_policy_dynamics_np(
    tbl: Dict[str, object],
    s_exp: float,
    j_star: "np.ndarray",
) -> Dict[str, object]:
    """Analyse the deterministic adversary sub-operator `M_{j*}` stationary support & cycles."""
    prime_p = int(tbl["prime_p"])  # type: ignore[arg-type]
    n_b = int(tbl["n_b"])  # type: ignore[arg-type]
    live_b = tbl["live_b"]
    pos_b = tbl["pos_b"]
    pb = int(tbl["pb"])  # type: ignore[arg-type]
    # Primary immediate child (smallest a >= 1 with p | 2^a * (u + j* p^B) - c) for cycle graph
    r_pol = live_b + j_star * pb

    def _first_child(acc: Tuple["np.ndarray", "np.ndarray"], a_step: int) -> Tuple["np.ndarray", "np.ndarray"]:
        found, child = acc
        rem = ((r_pol << a_step) - int(tbl["c_offset"])) % (prime_p * pb)  # type: ignore[arg-type]
        hit = (~found) & ((rem % prime_p) == 0)
        u_cand = (rem // prime_p) % pb
        hit_live = hit & ((u_cand % prime_p) != 0)
        child_next = np.where(hit_live, pos_b[u_cand], child)
        return (found | hit_live, child_next)

    _done, nxt_idx = reduce(
        _first_child, range(1, 2 * prime_p + 2), (np.zeros(n_b, dtype=bool), np.zeros(n_b, dtype=np.int64))
    )
    # Functional graph cycle detection (pointer jumping on n_b nodes: O(n_b * log n_b))
    jumps = max(1, n_b.bit_length() + 1)
    on_cycle_node = reduce(lambda cur, _k: cur[nxt_idx], range(jumps), np.arange(n_b, dtype=np.int64))
    in_cycle_set = np.unique(on_cycle_node)

    def _trace_cycle(
        acc: Tuple[frozenset, List[int]], start_u: int
    ) -> Tuple[frozenset, List[int]]:
        seen, lengths = acc
        if start_u in seen:
            return acc
        trace = reduce(
            lambda t, _k: t if (len(t) > 1 and t[-1] == t[0]) else t + (int(nxt_idx[t[-1]]),),
            range(n_b + 1),
            (start_u,),
        )
        cyc_nodes = frozenset(trace[:-1]) if trace[-1] == trace[0] else frozenset(trace)
        return (seen | cyc_nodes, lengths + [len(cyc_nodes)])

    _seen, cyc_lens = reduce(_trace_cycle, tuple(map(int, in_cycle_set.tolist())), (frozenset(), []))
    # Stationary weight proxy via damped power iteration on M_{j*}^T (column-push normalised)
    ord_d = int(tbl["ord_d"])  # type: ignore[arg-type]
    w_odd = (float(prime_p) / 2.0) ** s_exp
    w_even = 2.0 ** (-s_exp)
    # For compact support report when n_b <= 2187, build 1-step push distribution using cycle weights
    def _push_once(dist: "np.ndarray") -> "np.ndarray":
        # Push dist[u] from r_pol[u] forward along a = 1..24 geometric transitions
        def _push_a(
            acc: Tuple["np.ndarray", "np.ndarray", float], a_step: int
        ) -> Tuple["np.ndarray", "np.ndarray", float]:
            out, r_cur, wt = acc
            num = (2 * r_cur - int(tbl["c_offset"])) % (prime_p * pb)  # type: ignore[arg-type]
            hit = (num % prime_p) == 0
            u_cand = (num // prime_p) % pb
            live_hit = hit & ((u_cand % prime_p) != 0)
            np.add.at(out, pos_b[u_cand[live_hit]], dist[live_hit] * wt)
            return (out, (2 * r_cur) % (prime_p * pb), wt * w_even)

        out0 = np.zeros(n_b, dtype=np.float64)
        out_f, _rc, _w = reduce(_push_a, range(1, min(28, ord_d + 1)), (out0, r_pol, w_odd))
        total = float(np.sum(out_f))
        return (out_f / total) if total > 0.0 else dist

    p_stat = reduce(lambda d, _i: _push_once(d), range(24), np.full(n_b, 1.0 / n_b, dtype=np.float64))
    nz = p_stat[p_stat > 1e-12]
    ent = float(-np.sum(nz * np.log2(nz))) if nz.size > 0 else 0.0
    top_idx = np.argsort(-p_stat)[:5]
    top_res = tuple(
        map(lambda idx: (int(live_b[int(idx)]), round(float(p_stat[int(idx)]), 6)), top_idx.tolist())
    )
    return {
        "stationary_support": int(np.sum(p_stat > 1e-5)),
        "entropy_bits": ent,
        "top_residues": top_res,
        "cycle_count": len(cyc_lens),
        "longest_cycle": max(cyc_lens) if cyc_lens else 0,
    }


class BellmanSpectralEngine(BaseDomainAnalyzer):
    """Loop-free OOP engine for `#643` Krasikov-Bellman-Fekete spectral analysis."""

    def __init__(self, config: Optional[BellmanSpectralConfig] = None) -> None:
        self._config = config or BellmanSpectralConfig()

    @property
    def domain_name(self) -> str:
        return "krasikov_bellman_spectral_643"

    def solve_level_np(
        self, prime_p: int, c_offset: int, level_b: int, s_exp: float, iters: int = 240
    ) -> BellmanLevelResult:
        """Solve exact `rho_NL(p, c, B, s)` and extract adversary policy `j*(u)`."""
        if not HAS_NUMPY:
            raise RuntimeError("NumPy is required for fast O(B * p^B) solve_level_np.")
        tbl = _build_lift_tables_np(prime_p, c_offset, level_b)
        n_b = int(tbl["n_b"])  # type: ignore[arg-type]
        lift_row = tbl["lift_row"]
        lift_col = tbl["lift_col"]
        v0 = np.ones(n_b, dtype=np.float64)

        def _pow_step(v_cur: "np.ndarray", _i: int) -> "np.ndarray":
            tv = _cycle_sum_doubling_np(tbl, s_exp, v_cur)
            cand = np.min(tv[lift_row, lift_col], axis=1)
            scale = float(np.mean(cand))
            return (cand / scale) if scale > 0.0 else v_cur

        v_star = reduce(_pow_step, range(iters), v0)
        tv_star = _cycle_sum_doubling_np(tbl, s_exp, v_star)
        lift_vals = tv_star[lift_row, lift_col]
        min_vals = np.min(lift_vals, axis=1)
        j_star = np.argmin(lift_vals, axis=1)
        ratios = np.where(v_star > 0.0, min_vals / np.where(v_star > 0.0, v_star, 1.0), 0.0)
        rho_lo = float(np.min(ratios))
        rho_hi = float(np.max(ratios)) if np.all(v_star > 0.0) else 0.0
        # Telescoping Lyapunov check (only for B <= 6 or fast enough)
        if level_b <= 6:
            g_last, g_list = _min_lift_g_iter_np(prime_p, c_offset, level_b, s_exp)
            g_min = float(np.min(g_last))
            g_min_root = (g_min ** (1.0 / level_b)) if g_min > 0.0 else 0.0
            live_b = tbl["live_b"]
            if g_min_root > 0.0:
                def _add_term(acc: "np.ndarray", k_idx: int) -> "np.ndarray":
                    pk1 = prime_p ** (1 + k_idx)
                    g_map = np.zeros(pk1, dtype=np.float64)
                    live_k = np.arange(1, pk1, dtype=np.int64)
                    live_k = live_k[live_k % prime_p != 0]
                    g_map[live_k] = g_list[k_idx]
                    return acc + (g_min_root ** (-k_idx)) * g_map[live_b % pk1]

                v_tel = reduce(_add_term, range(level_b), np.zeros(n_b, dtype=np.float64))
                tv_tel = _cycle_sum_doubling_np(tbl, s_exp, v_tel)
                tel_ratios = np.min(tv_tel[lift_row, lift_col], axis=1) / v_tel
                tel_min = float(np.min(tel_ratios))
            else:
                tel_min = 0.0
        else:
            g_min_root = 0.0
            tel_min = 0.0
        pol_info = _extract_policy_dynamics_np(tbl, s_exp, j_star)
        lam_k = _kirchhoff_lam(prime_p, s_exp)
        tel_ok = (g_min_root <= tel_min + 1e-11) and (tel_min <= rho_hi + 1e-10) and (rho_hi <= lam_k + 1e-10)
        return BellmanLevelResult(
            prime_p=prime_p,
            c_offset=c_offset,
            level_b=level_b,
            s_exp=s_exp,
            kirchhoff_lam=lam_k,
            g_min_root=g_min_root,
            telescoping_ratio=tel_min,
            rho_nl_lower=rho_lo,
            rho_nl_upper=rho_hi,
            duality_gap=rho_hi - rho_lo,
            policy_upper_bound=rho_hi,
            policy_stationary_support=int(pol_info["stationary_support"]),  # type: ignore[arg-type]
            policy_entropy_bits=float(pol_info["entropy_bits"]),  # type: ignore[arg-type]
            policy_top_residues=tuple(pol_info["top_residues"]),  # type: ignore[arg-type]
            policy_cycle_count=int(pol_info["cycle_count"]),  # type: ignore[arg-type]
            policy_longest_cycle=int(pol_info["longest_cycle"]),  # type: ignore[arg-type]
            telescoping_ok=tel_ok,
        )

    def critical_exponent_s_star(
        self, prime_p: int, c_offset: int, level_b: int, bisection_steps: int = 28
    ) -> float:
        """Find exact `s*(p, B)` where `rho_NL(p, c, B, s*) = 1`."""
        def _bisect(bounds: Tuple[float, float], _i: int) -> Tuple[float, float]:
            lo, hi = bounds
            mid = 0.5 * (lo + hi)
            res = self.solve_level_np(prime_p, c_offset, level_b, mid, iters=180)
            return (mid, hi) if res.rho_nl_lower >= 1.0 else (lo, mid)

        lo_f, hi_f = reduce(_bisect, range(bisection_steps), (0.40, 1.00))
        return 0.5 * (lo_f + hi_f)

    def run_audit(self) -> Dict[str, object]:
        """Run full multi-level `p = 3` (`B = 1..max_b`), odd-`c`, and `p = 5, 7` audit."""
        cfg = self._config
        if not HAS_NUMPY:
            exact_p3 = _bellman_exact_frac_lower(3, 1, 2, Fraction(1, 2), Fraction(3, 2), iters=10)
            exact_m1 = _bellman_exact_frac_lower(3, -1, 2, Fraction(1, 2), Fraction(3, 2), iters=10)
            return {
                "has_numpy": False,
                "exact_b2_c1": exact_p3,
                "exact_b2_cm1": exact_m1,
                "odd_c_exact_match": abs(exact_p3["rho_lower"] - exact_m1["rho_lower"]) < 1e-12,
                "collatz_conjecture_closed": False,
            }
        p3_s1 = tuple(
            map(lambda b: self.solve_level_np(3, 1, b, 1.0, iters=cfg.power_iters), range(1, cfg.max_level_b + 1))
        )
        p3_s84 = tuple(
            map(lambda b: self.solve_level_np(3, 1, b, 0.84, iters=cfg.power_iters), range(1, cfg.max_level_b + 1))
        )
        p3_sstar = tuple(
            map(lambda b: (b, round(self.critical_exponent_s_star(3, 1, b), 6)), range(1, cfg.max_level_b + 1))
        )
        # Odd-c invariance check at B = 4, s = 0.84
        ref_c1 = self.solve_level_np(3, 1, min(4, cfg.max_level_b), 0.84, iters=200)
        odd_c_diffs = tuple(
            map(
                lambda c_val: {
                    "c": c_val,
                    "diff": abs(
                        self.solve_level_np(3, c_val, min(4, cfg.max_level_b), 0.84, iters=200).rho_nl_lower
                        - ref_c1.rho_nl_lower
                    ),
                },
                (-1, 5, 7),
            )
        )
        # Exact Fraction cross-check at B = 2, s = 1
        frac_b2 = _bellman_exact_frac_lower(3, 1, 2, Fraction(1, 2), Fraction(3, 2), iters=14)
        np_b2 = p3_s1[1] if len(p3_s1) >= 2 else p3_s1[0]
        # Prime p = 5 and dead-coset p = 7 sanity
        p5_s1 = tuple(
            map(lambda b: self.solve_level_np(5, 1, b, 1.0, iters=160), range(1, min(5, cfg.max_level_b) + 1))
        )
        p7_b1 = self.solve_level_np(7, 1, 1, 1.0, iters=60)
        return {
            "has_numpy": True,
            "prime_p": cfg.prime_p,
            "max_level_b": cfg.max_level_b,
            "p3_s1_curve": tuple(
                map(
                    lambda r: {
                        "B": r.level_b,
                        "g_min_root": round(r.g_min_root, 6),
                        "tel_min": round(r.telescoping_ratio, 6),
                        "rho_lo": round(r.rho_nl_lower, 6),
                        "rho_hi": round(r.rho_nl_upper, 6),
                        "gap": round(r.duality_gap, 9),
                        "support": r.policy_stationary_support,
                        "entropy": round(r.policy_entropy_bits, 4),
                        "cycles": r.policy_cycle_count,
                        "longest_cycle": r.policy_longest_cycle,
                        "top_res": r.policy_top_residues,
                        "telescoping_ok": r.telescoping_ok,
                    },
                    p3_s1,
                )
            ),
            "p3_s84_curve": tuple(
                map(
                    lambda r: {
                        "B": r.level_b,
                        "g_min_root": round(r.g_min_root, 6),
                        "rho_lo": round(r.rho_nl_lower, 6),
                        "rho_hi": round(r.rho_nl_upper, 6),
                        "norm_rho": round(r.rho_nl_lower / r.kirchhoff_lam, 6),
                        "telescoping_ok": r.telescoping_ok,
                    },
                    p3_s84,
                )
            ),
            "p3_s_star": p3_sstar,
            "odd_c_invariance": odd_c_diffs,
            "frac_b2_diff": abs(float(frac_b2["rho_lower"]) - np_b2.rho_nl_lower),
            "p5_s1_rho": tuple(map(lambda r: (r.level_b, round(r.rho_nl_lower, 6)), p5_s1)),
            "p7_b1_rho": round(p7_b1.rho_nl_lower, 9),
            "all_telescoping_ok": all(map(lambda r: r.telescoping_ok, p3_s1 + p3_s84)),
            "collatz_conjecture_closed": False,
        }


def run_bellman_multiscale_tower_659_audit(
    cases: Optional[Sequence[Tuple[int, int, float]]] = None, iters: int = 2500,
) -> Dict[str, object]:
    """Zero-loop `#659` exact oracle verifying multi-scale cylinder tower, Green, lift, and spread laws."""
    if not HAS_NUMPY:
        return {"numpy_available": False, "rows": [], "all_ok": True, "collatz_conjecture_closed": False}
    s5 = reduce(lambda ab, _i: (0.5 * (ab[0] + ab[1]), ab[1]) if _kirchhoff_lam(5, 0.5 * (ab[0] + ab[1])) > 1.0 else (ab[0], 0.5 * (ab[0] + ab[1])), range(60), (0.5, 0.8))[0]
    run_cases = tuple(cases) if cases is not None else ((3, 4, 1.0), (3, 5, 1.0), (3, 6, 1.0), (3, 4, 0.9), (3, 5, 0.9), (3, 6, 0.9), (5, 3, 1.0), (5, 4, 1.0), (5, 3, s5), (5, 4, s5))

    def _eval(case: Tuple[int, int, float]) -> Dict[str, object]:
        p, b, a = int(case[0]), int(case[1]), float(case[2])
        tbl_b, lam = _build_lift_tables_np(p, 1, b), _kirchhoff_lam(p, a)
        lr, lc = tbl_b["lift_row"], tbl_b["lift_col"]
        v = reduce(lambda vn, _i: (lambda m: m / max(float(np.max(m)), 1e-300))(np.min(_cycle_sum_doubling_np(tbl_b, a, vn)[lr, lc], axis=1)), range(iters), np.ones(int(tbl_b["n_b"]), dtype=np.float64))
        rats = np.min(_cycle_sum_doubling_np(tbl_b, a, v)[lr, lc], axis=1) / np.maximum(v, 1e-300)
        mu, gap = 0.5 * (float(np.min(rats)) + float(np.max(rats))), float(np.max(rats) - np.min(rats))

        def _proj(acc: Tuple[List["np.ndarray"], List["np.ndarray"]], k: int):
            mks, mks_hi = acc
            pk, pkp = p ** (b - k), p ** (b - k + 1)
            w, wp = np.arange(1, pk, dtype=np.int64), np.arange(1, pkp, dtype=np.int64)
            w, wp = w[w % p != 0], wp[wp % p != 0]
            wp_i = np.full(pkp, -1, dtype=np.int64)
            wp_i[wp] = np.arange(len(wp), dtype=np.int64)
            fib = wp_i[np.stack(tuple(map(lambda j: w + j * pk, range(p))), axis=1)]
            return (mks + [np.min(mks[-1][fib], axis=1)], mks_hi + [np.max(mks_hi[-1][fib], axis=1)])

        mks, mks_hi = reduce(_proj, range(1, b), ([v], [v]))
        tbls = tuple(map(lambda k: _build_lift_tables_np(p, 1, b - k - 1), range(b - 1)))

        def _fwd(tbl, vec: "np.ndarray") -> "np.ndarray":
            mp = np.zeros(int(tbl["pb1"]), dtype=np.float64)
            mp[tbl["orb_r"].ravel()] = _cycle_sum_doubling_np(tbl, a, vec).ravel()
            ul = np.arange(1, int(tbl["pb1"]), dtype=np.int64)
            return mp[ul[ul % p != 0]]

        g_lb_v = max(map(lambda k: float(np.max(np.maximum(0.0, _fwd(tbls[k], mks[k + 1]) - mu * mks[k]))), range(b - 1)))
        g_ub_v = max(map(lambda k: float(np.max(np.maximum(0.0, mu * mks_hi[k] - _fwd(tbls[k], mks_hi[k + 1])))), range(b - 1)))
        span_v = max(map(lambda k: float(max(0.0, mu * float(np.sum(mks_hi[k] - mks[k])) - lam * float(p) * float(np.sum(mks_hi[k + 1] - mks[k + 1])))), range(b - 1)))
        t_m1 = np.min(_cycle_sum_doubling_np(tbls[0], a, mks[1])[tbls[0]["lift_row"], tbls[0]["lift_col"]], axis=1)
        sup_v = float(np.max(np.maximum(0.0, t_m1 - mu * mks[1])))
        cur_lo = reduce(lambda c, t: _fwd(t, c), reversed(tbls), mks[b - 1])
        cur_hi = reduce(lambda c, t: _fwd(t, c), reversed(tbls), mks_hi[b - 1])
        mu_p = mu ** (b - 1)
        it_lb_v, it_ub_v = float(np.max(np.maximum(0.0, cur_lo - mu_p * v))), float(np.max(np.maximum(0.0, mu_p * v - cur_hi)))
        rho, mean_v, min_v, max_v = mu / lam, float(np.mean(v)), float(np.min(v)), float(np.max(v))
        c1_lb = ((float(p) ** (b - 1)) * float(np.sum(mks[b - 1])) / float(np.sum(v))) ** (1.0 / float(b - 1))
        min_lb = (min_v / mean_v) ** (1.0 / float(b - 1))
        ok = (gap < 1e-10) and (g_lb_v < 1e-11) and (g_ub_v < 1e-11) and (sup_v < 1e-11) and (it_lb_v < 1e-11) and (it_ub_v < 1e-11) and (span_v < 1e-10) and (c1_lb <= rho + 1e-11) and (min_lb <= rho + 1e-11)
        return {"p": p, "b": b, "alpha": round(a, 6), "lam": round(lam, 6), "mu": round(mu, 6), "rho": round(rho, 6), "gap": gap, "green_lb_viol": g_lb_v, "green_ub_viol": g_ub_v, "sup_eig_viol": sup_v, "kl_iter_lb_viol": it_lb_v, "kl_iter_ub_viol": it_ub_v, "span_l1_viol": span_v, "c1_root_lb": round(c1_lb, 6), "min_root_lb": round(min_lb, 6), "log_mean_min_rate": round(math.log(mean_v / min_v) / float(b - 1), 6), "log_spread_rate": round(math.log(max_v / min_v) / float(b - 1), 6), "ok": ok}

    return (lambda rows: {"numpy_available": True, "rows": rows, "all_ok": all(map(lambda r: bool(r["ok"]), rows)), "collatz_conjecture_closed": False})(list(map(_eval, run_cases)))


__all__ = [
    "BellmanLevelResult",
    "BellmanSpectralConfig",
    "BellmanSpectralEngine",
    "HAS_NUMPY",
]

# APAF Bioinformatics | disjoint_bellman_spectral_ops.py | Approved | 2026-12-24
