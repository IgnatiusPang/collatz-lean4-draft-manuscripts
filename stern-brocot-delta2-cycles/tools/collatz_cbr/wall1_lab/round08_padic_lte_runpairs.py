"""Round 8 (Sub-wall C / Baby Problem A): multi-prime p-adic valuation & LTE run-pair chains.

Tracks exact odd-prime valuations `v_p(x_t + c)` and `v_p(3 x_t + c)` for
`p in {5, 7, 11, 13, 17, 19}` across consecutive Syracuse run-pair quotients
`q_j -> q_{j+1}` inside `h_min = 2` chains (`L in [6B, 21B]` and `C_L^{aper}`):
1. `vp`, `padic_lte_prime_table`, `PadicLteSymbolicEngine`: exact prime orders `(d_p, e_p)`,
   Lifting-the-Exponent checks (`r = 1..40`), exact `p in {7, 17}` lag-2 parity exclusions,
   `q_j = c * qtilde_j` invariance (SymPy-guarded), and positive-lift `2^L`-shift identity.
2. `orbit_padic_runpair_trace`: verifies all 5 exact algebraic laws (`exact_viols = 0`) across
   `9` champions (`27..deep_B87`), canonical & deep primitive (`m > 306`) aperiodic foils,
   `Foil 3` (`c = 9, 27`), and `Foil 2` (`5x+1@7`, which breaks `a = 3` within-run constancy).
3. `tree_padic_valuation_audit`: exact/uniform-sampled `C_L^{aper}` (`L = 8..16`) audits on full
   trees and low-`z_L` tubes against `{1,5,17}`-excised, `1^K`-matched, odd-`c` rescaled, and
   exact word-matched Haar-`Z_p` controls.
4. `PadicLteRunPairConfig`, `PadicLteRunPairReport`, `PadicLteRunPairEngine`,
   `PadicLteRunPairAnalyzer`, and `round08_triage_specs`.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, chain, product, takewhile
import math
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    CANONICAL_APER_FOILS_4,
    CANONICAL_CHAMPIONS_9,
    DEEP_PRIMITIVE_FOILS_4,
    FOIL2_CONTROL,
    FOIL3_SCALED_CONTROLS,
    FREE_BALLOT_DEPTHS,
    NEG1_CYCLE_POLES,
    mean_float as _mean_f,
    sample_sequence_seeded,
)
from .models import Orbit, ShortcutMap
from .odd_jacobi_newton_ops import jacobi_symbol
from .post598_algebra_primitives import RunPairChainExtractor
from .rapid_triage import TriageHypothesisSpec, TriageMetric
from .signed_transport_zsigmondy_ops import mult_order_mod_prime
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = None

ODD_PRIMES_R08: Tuple[int, ...] = (5, 7, 11, 13, 17, 19)
LEGENDRE_3MOD4_PRIMES: Tuple[int, ...] = (7, 11, 19)
HAAR_VP_BIT_MEAN: float = sum(map(lambda p: math.log2(float(p)) / float(p - 1), ODD_PRIMES_R08))

ROUND08_CHAMPIONS: Tuple[Tuple[int, str], ...] = CANONICAL_CHAMPIONS_9
ROUND08_CANONICAL_FOILS: Tuple[Tuple[int, int, int, str], ...] = CANONICAL_APER_FOILS_4
ROUND08_DEEP_PRIMITIVE_FOILS: Tuple[Tuple[int, int, int, str], ...] = DEEP_PRIMITIVE_FOILS_4
ROUND08_FOIL3_CONTROLS: Tuple[Tuple[int, int, int, str], ...] = FOIL3_SCALED_CONTROLS
ROUND08_FOIL2_CONTROL: Tuple[int, int, int, str] = FOIL2_CONTROL
EXC_NEG1_CYCLE: frozenset = NEG1_CYCLE_POLES
FREE_DEPTHS_R08: frozenset = FREE_BALLOT_DEPTHS


def vp(n_val: int, prime: int) -> int:
    """Return exact loop-free `p`-adic valuation `v_p(n_val)` (`0` when `n_val == 0`)."""
    abs_n = abs(int(n_val))
    p_i = int(prime)
    if abs_n == 0 or p_i < 2 or (abs_n % p_i) != 0:
        return 0
    bound = max(1, abs_n.bit_length() + 1)
    divs = accumulate(range(bound), lambda acc, _: acc // p_i, initial=abs_n)
    return len(tuple(takewhile(lambda v: v > 0 and (v % p_i) == 0, divs)))





def _active_primes(c_val: int, primes: Sequence[int]) -> Tuple[int, ...]:
    return tuple(filter(lambda p: (int(c_val) % int(p)) != 0, primes))


def _haar_bit_mean(primes: Sequence[int]) -> float:
    return sum(map(lambda p: math.log2(float(p)) / float(p - 1), primes))


def _dp_ep_map(primes: Sequence[int]) -> Dict[int, Tuple[int, int]]:
    def _pair(p: int) -> Tuple[int, Tuple[int, int]]:
        d_p = mult_order_mod_prime(2, p)
        e_p = mult_order_mod_prime((3 * pow(2, -1, p)) % p, p)
        return (p, (d_p, e_p))

    return dict(map(_pair, primes))


def padic_lte_prime_table(primes: Sequence[int] = ODD_PRIMES_R08) -> Dict[str, object]:
    """Certify `(d_p, e_p)`, non-Wieferich base valuation, LTE (`r = 1..40`), & `p=7,17` rules."""
    de_map = _dp_ep_map(primes)

    def _row(p: int) -> Dict[str, object]:
        d_p, e_p = de_map[p]
        v_base = vp((1 << d_p) - 1, p)
        lte_bad = sum(
            map(
                lambda r: int(vp((1 << r) - 1, p) != ((1 + vp(r, p)) if (r % d_p) == 0 else 0)),
                range(1, 41),
            )
        )
        return {
            "p": int(p), "d_p": int(d_p), "e_p": int(e_p), "mod4": int(p % 4),
            "v_p_base": int(v_base), "non_wieferich": bool(v_base == 1), "lte_viols": int(lte_bad),
        }

    rows = tuple(map(_row, primes))
    p7_bad = sum(map(lambda ab: int((pow(3, ab[0]) + (1 << ab[1])) % 7 == 0), product(range(0, 13, 2), range(13))))
    p17_bad = sum(map(lambda ab: int((pow(3, ab[0]) + (1 << ab[1])) % 17 == 0), product(range(1, 17, 2), range(17))))
    lte_viols = sum(map(lambda r: int(r["lte_viols"]) + int(not bool(r["non_wieferich"])), rows))
    lag2_viols = int(p7_bad + p17_bad)
    return {
        "rows": list(rows), "haar_vp_bit_mean": round(_haar_bit_mean(primes), 8),
        "lte_viols": int(lte_viols), "lag2_p7_p17_viols": lag2_viols,
        "exact_viols": int(lte_viols + lag2_viols),
    }


@dataclass(frozen=True)
class PadicLteSymbolicResult:
    """Surgical SymPy + exact-integer verification for multi-prime LTE run-pair algebra."""

    has_sympy: bool
    horizon_l: int
    prime_table: Tuple[Dict[str, object], ...]
    haar_vp_bit_mean: float
    lte_viols: int
    lag2_p7_p17_viols: int
    sympy_viols: int
    shift_2l_viols: int
    n_aper_leaves: int
    foil1a_shift_frac: float
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "has_sympy": self.has_sympy, "horizon_l": self.horizon_l,
            "prime_table": list(self.prime_table),
            "haar_vp_bit_mean": round(self.haar_vp_bit_mean, 8),
            "lte_viols": self.lte_viols, "lag2_p7_p17_viols": self.lag2_p7_p17_viols,
            "sympy_viols": self.sympy_viols, "shift_2l_viols": self.shift_2l_viols,
            "n_aper_leaves": self.n_aper_leaves,
            "foil1a_shift_frac": round(self.foil1a_shift_frac, 6),
            "exact_viols": self.exact_viols,
        }


class PadicLteSymbolicEngine(BaseSymbolicTriageEngine):
    """Surgical `HAS_SYMPY`-guarded verifier for `q_j = c * qtilde_j`, LTE, & `2^L`-shift laws."""

    @staticmethod
    def analyse(horizon_l: int = 8, primes: Sequence[int] = ODD_PRIMES_R08) -> PadicLteSymbolicResult:
        eff_l = max(6, min(12, int(horizon_l)))
        ptbl = padic_lte_prime_table(primes)
        sympy_bad = 0
        if HAS_SYMPY and sp is not None:
            qt0, c_sym = sp.symbols("qt0 c")
            u0, u1, r0, r1 = 2, 1, 2, 1
            qt1 = (sp.Integer(3 ** u0) * qt0 + sp.Integer((1 << r0) - 1)) / sp.Integer(1 << (r0 + u1))
            qt2 = (sp.Integer(3 ** u1) * qt1 + sp.Integer((1 << r1) - 1)) / sp.Integer(1 << (r1 + 1))
            rel1 = sp.simplify(sp.Integer(1 << (r0 + u1)) * (c_sym * qt1) - sp.Integer(3 ** u0) * (c_sym * qt0) - c_sym * sp.Integer((1 << r0) - 1))
            d2_exact = (3 ** u1) * ((1 << r0) - 1) + (1 << (r0 + u1)) * ((1 << r1) - 1)
            rel2 = sp.simplify(sp.Integer(1 << (r0 + u1 + r1 + 1)) * (c_sym * qt2) - sp.Integer(3 ** (u0 + u1)) * (c_sym * qt0) - c_sym * sp.Integer(d2_exact))
            sympy_bad = int(rel1 != 0) + int(rel2 != 0)

        pos_tree = ExactAdelicPrunedTree.build(eff_l, 3, 1)
        ap_leaves = tuple(filter(lambda nd: not all(map(lambda b: b == 1, nd.coord.word_bits)), pos_tree.leaves))
        mod_l = 1 << eff_l

        def _chk_shift(nd: PrunedTreeNode) -> Tuple[int, int]:
            bits = nd.coord.word_bits
            u0_v = len(tuple(takewhile(lambda b: b == 1, bits)))
            if u0_v <= 0 or u0_v >= eff_l:
                return (0, 0)
            z_p = nd.coord.z_address
            z_n = (mod_l - z_p) % mod_l
            q0_p = (z_p + 1) >> u0_v
            q0_n = (z_n - 1) >> u0_v
            s_pow = eff_l - u0_v
            bad_int = int((q0_p + q0_n) != (1 << s_pow))
            bad_mod = sum(map(lambda p: int((q0_n % p) != ((pow(2, s_pow, p) - q0_p) % p)), primes))
            diff_vp = int(any(map(lambda p: vp(q0_p, p) != vp(q0_n, p), primes)))
            return (bad_int + bad_mod, diff_vp)

        chk_res = tuple(map(_chk_shift, ap_leaves))
        shift_bad = sum(map(lambda t: t[0], chk_res))
        diff_cnt = sum(map(lambda t: t[1], chk_res))
        shift_frac = (float(diff_cnt) / float(len(ap_leaves))) if ap_leaves else 0.0
        lte_v = int(ptbl["lte_viols"])
        lag2_v = int(ptbl["lag2_p7_p17_viols"])
        return PadicLteSymbolicResult(
            has_sympy=HAS_SYMPY, horizon_l=eff_l,
            prime_table=tuple(ptbl["rows"]),  # type: ignore[arg-type]
            haar_vp_bit_mean=float(ptbl["haar_vp_bit_mean"]),
            lte_viols=lte_v, lag2_p7_p17_viols=lag2_v, sympy_viols=sympy_bad,
            shift_2l_viols=shift_bad, n_aper_leaves=len(ap_leaves),
            foil1a_shift_frac=shift_frac,
            exact_viols=lte_v + lag2_v + sympy_bad + shift_bad,
        )


def _trace_aper_orbit(a_val: int, c_val: int, x0: int, max_steps: int = 900) -> Tuple[Orbit, int, int]:
    """Return `(aper_orbit, ballot_L, aper_L)` for `(a_val, c_val, x0)` inside strict ballot."""
    smap = ShortcutMap(a_val, c_val)

    def _step(
        acc: Tuple[int, int, bool, bool, set, Tuple[int, ...], int, int], t_idx: int,
    ) -> Tuple[int, int, bool, bool, set, Tuple[int, ...], int, int]:
        x_cur, m_cur, alive_b, alive_a, seen, bits_a, bl_cur, al_cur = acc
        if not alive_b:
            return acc
        bit_t = x_cur & 1
        x_nxt, m_nxt = smap.step(x_cur), m_cur + bit_t
        if x_nxt <= 0 or (a_val ** m_nxt) <= (1 << t_idx):
            return (x_nxt, m_nxt, False, False, seen, bits_a, bl_cur, al_cur)
        is_new = x_nxt not in seen
        seen_nxt = set(seen)
        seen_nxt.add(x_nxt)
        if alive_a and is_new:
            return (x_nxt, m_nxt, True, True, seen_nxt, bits_a + (bit_t,), t_idx, t_idx)
        return (x_nxt, m_nxt, True, False, seen_nxt, bits_a, t_idx, al_cur)

    res = reduce(_step, range(1, max_steps + 1), (x0, 0, True, True, {x0}, (), 0, 0))
    return (smap.orbit(x0, res[7]), res[6], res[7])


def _ultrametric_ok(v_qj: int, v_qjk: int, v_dk: int) -> bool:
    if v_dk == 0:
        return min(v_qj, v_qjk) == 0
    if v_qj < v_dk:
        return v_qjk == v_qj
    if v_qj > v_dk:
        return v_qjk == v_dk
    return v_qjk >= v_dk


def _zero_chain_summary(
    label: str, a_val: int, c_val: int, x0: int, b_bits: int, ballot_l: int, aper_l: int,
    foil2_broken: bool = False,
) -> Dict[str, object]:
    return {
        "label": label, "a_val": a_val, "c_val": c_val, "x0_bits": b_bits,
        "ballot_l": ballot_l, "aper_l": aper_l, "n_pairs": 0, "h_min": 0,
        "exact_viols": 0, "within_run_viols": 0, "cross_repul_viols": 0,
        "lag1_lte_viols": 0, "lagk_lte_viols": 0, "residue_lock_viols": 0,
        "foil2_within_run_broken": foil2_broken, "vp_bit_mean_q": 0.0, "vp_bit_excess_q": 0.0,
        "vp_bit_mean_pair": 0.0, "vp_bit_excess_pair": 0.0, "lag2_cohit_excess": 0.0,
        "lag3_cohit_excess": 0.0, "lte_lift_rate": 0.0, "lte_res_count": 0,
        "cross_prime_mean_excess": 0.0, "cross_prime_max_excess": 0.0, "legendre_raw_match": 0.0,
        "legendre_cnorm_match": 0.0, "legendre_uncond_bias": 0.0, "osc_3x_p5_excess": 0.0,
        "max_p_hit_streak": 0,
    }


def _eval_a3_chain_metrics(
    orb: Orbit, label: str, b_bits: int, ballot_l: int, aper_l: int,
    primes: Sequence[int], de_map: Dict[int, Tuple[int, int]],
) -> Dict[str, object]:
    c_val = int(orb.map.c)
    chain_obj = RunPairChainExtractor.extract(orb)
    n_pairs = chain_obj.num_pairs
    if n_pairs == 0:
        return _zero_chain_summary(label, 3, c_val, int(orb.x0), b_bits, ballot_l, aper_l)
    act_p = _active_primes(c_val, primes)
    haar_act = _haar_bit_mean(act_p)
    states = orb.states
    q_vals, u_vals, r_vals, h_starts = chain_obj.q_vals, chain_obj.u_vals, chain_obj.r_vals, chain_obj.odd_run_starts
    log_p = dict(map(lambda p: (p, math.log2(float(p))), act_p))

    # Law 1: within-run constancy `v_p(x_{t_j+s}+c) == v_p(q_j)` for all `p in P`
    def _chk_run(j: int) -> int:
        t0, u_j, q_j = h_starts[j], u_vals[j], q_vals[j]
        vp_q = tuple(map(lambda p: vp(q_j, p), primes))
        return sum(map(lambda sp_idx: sum(map(lambda pi: int(vp(states[t0 + sp_idx] + c_val, primes[pi]) != vp_q[pi]), range(len(primes)))), range(u_j + 1)))

    within_v = sum(map(_chk_run, range(len(q_vals))))

    # Law 2: cross-repulsion & within-run `3x_t+c` stats (including `p = 5` period-2 check)
    odd_ts = tuple(filter(lambda t: (states[t] & 1) == 1, range(len(states) - 1)))
    cross_v = sum(map(lambda t: sum(map(lambda p: int(min(vp(states[t] + c_val, p), vp(3 * states[t] + c_val, p)) > 0), act_p)), odd_ts))
    pair_bits_sum = sum(map(lambda t: sum(map(lambda p: float(vp(states[t] + c_val, p) + vp(3 * states[t] + c_val, p)) * log_p[p], act_p)), odd_ts))
    vp_bit_mean_pair = (pair_bits_sum / float(len(odd_ts))) if odd_ts else 0.0

    def _p5_osc_run(j: int) -> Tuple[int, int]:
        if 5 not in act_p or u_vals[j] < 2:
            return (0, 0)
        t0 = h_starts[j]
        hits = sum(map(lambda s: int(vp(3 * states[t0 + s] + c_val, 5) > 0), range(u_vals[j])))
        return (hits, u_vals[j])

    p5_pairs = tuple(map(_p5_osc_run, range(len(q_vals))))
    p5_hits, p5_tot = sum(map(lambda t: t[0], p5_pairs)), sum(map(lambda t: t[1], p5_pairs))
    osc_p5_exc = (float(p5_hits) / float(p5_tot) - 0.20) if p5_tot > 0 else 0.0

    # Precompute `v_p(q_j)` table over active primes
    vp_tbl = tuple(map(lambda q_j: dict(map(lambda p: (p, vp(q_j, p)), act_p)), q_vals))
    vp_bit_mean_q = _mean_f(tuple(map(lambda d: sum(map(lambda p: float(d[p]) * log_p[p], act_p)), vp_tbl)))

    # Laws 3 & 5: lag-1 LTE & post-hit residue / Legendre lock
    def _chk_lag1(j: int) -> Tuple[int, int, int, int, int, int, int]:
        r_j, u_next = r_vals[j], u_vals[j + 1]
        q_next = q_vals[j + 1]
        def _one_p(p: int) -> Tuple[int, int, int, int, int, int, int]:
            d_p = de_map[p][0]
            vj, vn = vp_tbl[j][p], vp_tbl[j + 1][p]
            if (r_j % d_p) != 0:
                bad_l = int(min(vj, vn) != 0)
                bad_r = 0
                res_cnt, res_lift = 0, 0
                leg_tot, leg_raw, leg_cn = 0, 0, 0
                if vj >= 1:
                    pmod = p ** vj
                    rhs = (c_val * ((1 << r_j) - 1)) % pmod
                    lhs = (pow(2, r_j + u_next, pmod) * (q_next % pmod)) % pmod
                    bad_r = int(lhs != rhs)
                    if p in LEGENDRE_3MOD4_PRIMES:
                        pred_pos = jacobi_symbol(((1 << r_j) - 1) * pow(2, r_j + u_next, p), p)
                        obs_leg = jacobi_symbol(q_next, p)
                        c_leg = jacobi_symbol(c_val % p, p)
                        leg_tot = 1
                        leg_raw = int(obs_leg == pred_pos)
                        leg_cn = int(obs_leg == c_leg * pred_pos)
                return (bad_l, bad_r, res_cnt, res_lift, leg_tot, leg_raw, leg_cn)
            nu = 1 + vp(r_j, p)
            bad_l = int(not _ultrametric_ok(vj, vn, nu))
            res_cnt = int(vj == nu)
            res_lift = int(vj == nu and vn > nu)
            return (bad_l, 0, res_cnt, res_lift, 0, 0, 0)
        res = tuple(map(_one_p, act_p))
        return tuple(map(lambda idx: sum(map(lambda t: t[idx], res)), range(7)))  # type: ignore[return-value]

    l1_rows = tuple(map(_chk_lag1, range(n_pairs)))
    lag1_v = sum(map(lambda t: t[0], l1_rows))
    res_v = sum(map(lambda t: t[1], l1_rows))
    res_c1 = sum(map(lambda t: t[2], l1_rows))
    lift_c1 = sum(map(lambda t: t[3], l1_rows))
    leg_tot = sum(map(lambda t: t[4], l1_rows))
    leg_raw_ok = sum(map(lambda t: t[5], l1_rows))
    leg_cn_ok = sum(map(lambda t: t[6], l1_rows))

    # Law 4: lag-k (k = 2, 3, 4) LTE & `p = 7, 17` lag-2 parity exclusions on `h_min = 2`
    def _audit_lagk(k_lag: int) -> Tuple[int, float, int, int]:
        wins = chain_obj.window_eliminants(k_lag)
        if not wins:
            return (0, 0.0, 0, 0)
        def _one_win(w: Dict[str, object]) -> Tuple[int, float, float, int, int, int]:
            i0, d_w = int(w["start_pair"]), int(w["D_w"])
            short_ok = all(map(lambda off: r_vals[i0 + off] <= 2, range(k_lag)))
            def _one_p(p: int) -> Tuple[int, int, int, int, int]:
                v_dk = vp(d_w, p)
                vj, vn = vp_tbl[i0][p], vp_tbl[i0 + k_lag][p]
                bad = int(not _ultrametric_ok(vj, vn, v_dk))
                if k_lag == 2 and short_ok:
                    alpha = u_vals[i0 + 1] + int(r_vals[i0] == 2) - int(r_vals[i0 + 1] == 2)
                    if p == 7 and (alpha & 1) == 0 and v_dk > 0:
                        bad += 1
                    if p == 17 and (alpha & 1) == 1 and v_dk > 0:
                        bad += 1
                rc = int(v_dk >= 1 and vj == v_dk)
                rl = int(v_dk >= 1 and vj == v_dk and vn > v_dk)
                return (bad, int(vj > 0 and vn > 0), int(v_dk > 0), rc, rl)
            pres = tuple(map(_one_p, act_p))
            b_tot = sum(map(lambda t: t[0], pres))
            obs_co = _mean_f(tuple(map(lambda t: float(t[1]), pres))) if short_ok else 0.0
            exp_co = _mean_f(tuple(map(lambda idx: float(pres[idx][2]) / float(act_p[idx]), range(len(act_p))))) if short_ok else 0.0
            return (b_tot, obs_co, exp_co, int(short_ok), sum(map(lambda t: t[3], pres)), sum(map(lambda t: t[4], pres)))
        wrows = tuple(map(_one_win, wins))
        bad_s = sum(map(lambda t: t[0], wrows))
        sh_rows = tuple(filter(lambda t: t[3] == 1, wrows))
        co_exc = _mean_f(tuple(map(lambda t: t[1] - t[2], sh_rows))) if sh_rows else 0.0
        return (bad_s, co_exc, sum(map(lambda t: t[4], wrows)), sum(map(lambda t: t[5], wrows)))

    lk_res = tuple(map(_audit_lagk, (2, 3, 4)))
    lagk_v = sum(map(lambda t: t[0], lk_res))
    tot_rc = res_c1 + sum(map(lambda t: t[2], lk_res[:2]))
    tot_rl = lift_c1 + sum(map(lambda t: t[3], lk_res[:2]))
    lte_lift_rate = (float(tot_rl) / float(tot_rc)) if tot_rc > 0 else 0.0

    # Cross-prime lag-1 transfer on `h_min = 2` (`r_j <= 2`) steps
    short_js = tuple(filter(lambda j: r_vals[j] <= 2, range(n_pairs)))
    def _xp_pair(pp: Tuple[int, int]) -> float | None:
        p1, p2 = pp
        hit_j = tuple(filter(lambda j: vp_tbl[j][p1] > 0, short_js))
        if not hit_j:
            return None
        cnt2 = sum(map(lambda j: int(vp_tbl[j + 1][p2] > 0), hit_j))
        return (float(cnt2) / float(len(hit_j))) - (1.0 / float(p2))
    xp_vals = tuple(filter(lambda v: v is not None, map(_xp_pair, filter(lambda ab: ab[0] != ab[1], product(act_p, act_p)))))
    xp_mean = _mean_f(xp_vals)  # type: ignore[arg-type]
    xp_max = max(xp_vals, default=0.0)  # type: ignore[type-var]

    # Unconditioned `(c/p)`-normalised Legendre bias on `p !| q_j`
    leg_p = tuple(filter(lambda p: p in LEGENDRE_3MOD4_PRIMES, act_p))
    def _leg_uncond(p: int) -> Tuple[int, int]:
        c_leg = jacobi_symbol(c_val % p, p)
        hits = tuple(filter(lambda q_j: (q_j % p) != 0, q_vals))
        return (sum(map(lambda q_j: c_leg * jacobi_symbol(q_j, p), hits)), len(hits))
    lu_rows = tuple(map(_leg_uncond, leg_p))
    lu_tot = sum(map(lambda t: t[1], lu_rows))
    leg_uncond = (float(sum(map(lambda t: t[0], lu_rows))) / float(lu_tot)) if lu_tot > 0 else 0.0

    # Longest consecutive `P`-hit streak on `q_vals`
    def _streak_step(acc: Tuple[int, int], d: Dict[int, int]) -> Tuple[int, int]:
        cur, best = acc
        hit = any(map(lambda p: d[p] > 0, act_p))
        nxt = (cur + 1) if hit else 0
        return (nxt, max(best, nxt))
    max_streak = reduce(_streak_step, vp_tbl, (0, 0))[1]
    tot_v = within_v + cross_v + lag1_v + lagk_v + res_v
    return {
        "label": label, "a_val": 3, "c_val": c_val, "x0_bits": b_bits,
        "ballot_l": ballot_l, "aper_l": aper_l, "n_pairs": n_pairs, "h_min": chain_obj.h_min,
        "exact_viols": tot_v, "within_run_viols": within_v, "cross_repul_viols": cross_v,
        "lag1_lte_viols": lag1_v, "lagk_lte_viols": lagk_v, "residue_lock_viols": res_v,
        "foil2_within_run_broken": False,
        "vp_bit_mean_q": round(vp_bit_mean_q, 6), "vp_bit_excess_q": round(vp_bit_mean_q - haar_act, 6),
        "vp_bit_mean_pair": round(vp_bit_mean_pair, 6), "vp_bit_excess_pair": round(vp_bit_mean_pair - 2.0 * haar_act, 6),
        "lag2_cohit_excess": round(lk_res[0][1], 6), "lag3_cohit_excess": round(lk_res[1][1], 6),
        "lte_lift_rate": round(lte_lift_rate, 6), "lte_res_count": int(tot_rc),
        "cross_prime_mean_excess": round(xp_mean, 6), "cross_prime_max_excess": round(xp_max, 6),
        "legendre_raw_match": round((float(leg_raw_ok) / float(leg_tot)) if leg_tot > 0 else 0.0, 6),
        "legendre_cnorm_match": round((float(leg_cn_ok) / float(leg_tot)) if leg_tot > 0 else 0.0, 6),
        "legendre_uncond_bias": round(leg_uncond, 6), "osc_3x_p5_excess": round(osc_p5_exc, 6),
        "max_p_hit_streak": int(max_streak),
    }


def orbit_padic_runpair_trace(
    a_val: int, c_val: int, x0: int, max_steps: int = 900, primes: Sequence[int] = ODD_PRIMES_R08,
    label: str | None = None,
) -> Dict[str, object]:
    """Audit all 5 exact multi-prime valuation/LTE laws & Channels C1-C3 on one orbit."""
    tag = label if label is not None else f"{a_val}x{c_val:+d}@{x0}"
    orb, ballot_l, aper_l = _trace_aper_orbit(a_val, c_val, x0, max_steps=max_steps)
    b_bits = max(1, x0.bit_length() - 1)
    if a_val != 3:
        # Foil 2 (`5x+1`): odd steps multiply `3x+1`, NOT `x+1`, breaking `a=3` within-run constancy.
        states = orb.states
        odd_ts = tuple(filter(lambda t: (states[t] & 1) == 1 and t + 1 < len(states) and (states[t + 1] & 1) == 1, range(len(states) - 1)))
        broken = any(map(lambda t: any(map(lambda p: vp(states[t] + c_val, p) != vp(states[t + 1] + c_val, p), primes)), odd_ts))
        act_p = _active_primes(c_val, primes)
        haar_act = _haar_bit_mean(act_p)
        log_p = dict(map(lambda p: (p, math.log2(float(p))), act_p))
        all_odd = tuple(filter(lambda t: (states[t] & 1) == 1, range(len(states) - 1)))
        pair_m = _mean_f(tuple(map(lambda t: sum(map(lambda p: float(vp(states[t] + c_val, p) + vp(a_val * states[t] + c_val, p)) * log_p[p], act_p)), all_odd)))
        rep = _zero_chain_summary(tag, a_val, c_val, x0, b_bits, ballot_l, aper_l, foil2_broken=broken)
        rep["vp_bit_mean_pair"] = round(pair_m, 6)
        rep["vp_bit_excess_pair"] = round(pair_m - 2.0 * haar_act, 6)
        return rep
    return _eval_a3_chain_metrics(orb, tag, b_bits, ballot_l, aper_l, primes, _dp_ep_map(primes))


def _is_aper_lift(z_val: int, c_val: int, horizon_l: int) -> bool:
    if c_val == 1:
        st = ShortcutMap(3, 1).orbit(z_val, horizon_l).states
        return len(set(st)) == len(st)
    st = ShortcutMap(3, c_val).orbit(z_val, horizon_l).states
    if len(set(st)) != len(st):
        return False
    return (not any(map(lambda s: s in EXC_NEG1_CYCLE, st))) if c_val == -1 else True


def _leaf_chain_stats(z_val: int, c_val: int, horizon_l: int, primes: Sequence[int], de_map: Dict[int, Tuple[int, int]]) -> Dict[str, object]:
    orb = ShortcutMap(3, c_val).orbit(z_val, horizon_l)
    res = _eval_a3_chain_metrics(orb, "", max(1, z_val.bit_length() - 1), horizon_l, horizon_l, primes, de_map)
    return res


def _agg_leaf_group(rows: Sequence[Dict[str, object]]) -> Dict[str, object]:
    valid = tuple(filter(lambda r: int(r["n_pairs"]) > 0, rows))
    if not valid:
        return {"n": 0, "vp_exc_q": 0.0, "vp_exc_pair": 0.0, "lag2_exc": 0.0, "xp_mean": 0.0, "leg_bias": 0.0, "exact_viols": 0}
    return {
        "n": len(valid),
        "vp_exc_q": round(_mean_f(tuple(map(lambda r: float(r["vp_bit_excess_q"]), valid))), 5),
        "vp_exc_pair": round(_mean_f(tuple(map(lambda r: float(r["vp_bit_excess_pair"]), valid))), 5),
        "lag2_exc": round(_mean_f(tuple(map(lambda r: float(r["lag2_cohit_excess"]), valid))), 5),
        "xp_mean": round(_mean_f(tuple(map(lambda r: float(r["cross_prime_mean_excess"]), valid))), 5),
        "leg_bias": round(_mean_f(tuple(map(lambda r: float(r["legendre_uncond_bias"]), valid))), 5),
        "exact_viols": sum(map(lambda r: int(r["exact_viols"]), valid)),
    }


def _sample_nodes(nodes: Sequence[PrunedTreeNode], max_sample: int, rng: random.Random) -> Tuple[PrunedTreeNode, ...]:
    return sample_sequence_seeded(nodes, max_sample, rng=rng, preserve_order=False)


def tree_padic_valuation_audit(
    horizon_l: int, seed: int = 42, max_sample: int = 256, primes: Sequence[int] = ODD_PRIMES_R08,
) -> Dict[str, object]:
    """Audit Channels C1-C3 on `C_L^{aper}` (full tree & low-`z_L` tube) vs foils & nulls."""
    eff_l = int(horizon_l)
    mod_l = 1 << eff_l
    k_exc = max(2, eff_l // 2)
    w_cap = 1 << k_exc
    rng = random.Random(seed + 97 * eff_l)
    de_map = _dp_ep_map(primes)
    pos_tree = ExactAdelicPrunedTree.build(eff_l, 3, 1)
    neg_tree = ExactAdelicPrunedTree.build(eff_l, 3, -1)
    not_1l = lambda nd: not all(map(lambda b: b == 1, nd.coord.word_bits))
    not_1k = lambda nd: not all(map(lambda b: b == 1, nd.coord.word_bits[:k_exc]))

    pos_ap_all = tuple(filter(not_1l, pos_tree.leaves))
    pos_1k_all = tuple(filter(not_1k, pos_tree.leaves))
    neg_ap_all = tuple(filter(lambda nd: _is_aper_lift(nd.coord.z_address, -1, eff_l), neg_tree.leaves))
    neg_1k_all = tuple(filter(not_1k, neg_tree.leaves))

    pos_ap = _sample_nodes(pos_ap_all, max_sample, rng)
    neg_ap = _sample_nodes(neg_ap_all, max_sample, rng)
    neg_1k = _sample_nodes(neg_1k_all, max_sample, rng)
    pos_lowz = _sample_nodes(tuple(filter(lambda nd: nd.coord.z_address < w_cap, pos_1k_all)), max_sample, rng)
    neg_lowz = _sample_nodes(tuple(filter(lambda nd: nd.coord.z_address < w_cap, neg_1k_all)), max_sample, rng)

    pos_ap_rows = tuple(map(lambda nd: _leaf_chain_stats(nd.coord.z_address, 1, eff_l, primes, de_map), pos_ap))
    neg_ap_rows = tuple(map(lambda nd: _leaf_chain_stats(nd.coord.z_address, -1, eff_l, primes, de_map), neg_ap))
    neg_1k_rows = tuple(map(lambda nd: _leaf_chain_stats(nd.coord.z_address, -1, eff_l, primes, de_map), neg_1k))
    # Odd-`c` modular rescaling control (`c = -1` lifted onto `pos_ap` words)
    resc_rows = tuple(map(lambda nd: _leaf_chain_stats((mod_l - nd.coord.z_address) % mod_l, -1, eff_l, primes, de_map), pos_ap))
    # Extra aperiodic foils lifted from `pos_ap` strict-ballot words
    def _foil_group(c_f: int) -> Dict[str, object]:
        z_lifts = tuple(map(lambda nd: (c_f * nd.coord.z_address) % mod_l, pos_ap))
        ap_zs = tuple(filter(lambda zv: _is_aper_lift(zv, c_f, eff_l), z_lifts))
        return _agg_leaf_group(tuple(map(lambda zv: _leaf_chain_stats(zv, c_f, eff_l, primes, de_map), ap_zs)))

    f23_g = _foil_group(-23)
    f5_g = _foil_group(5)
    f13_g = _foil_group(13)
    # Random odd `q_j`-free baseline via random odd `z_0` in `[1, 2^L)` under `3x+1`
    rnd_zs = tuple(rng.sample(range(1, mod_l, 2), min(len(pos_ap), mod_l // 2))) if pos_ap else ()
    rnd_rows = tuple(map(lambda zv: _leaf_chain_stats(zv, 1, eff_l, primes, de_map), rnd_zs))
    pos_lz_rows = tuple(map(lambda nd: _leaf_chain_stats(nd.coord.z_address, 1, eff_l, primes, de_map), pos_lowz))
    neg_lz_rows = tuple(map(lambda nd: _leaf_chain_stats(nd.coord.z_address, -1, eff_l, primes, de_map), neg_lowz))

    groups = {
        "pos_ap": _agg_leaf_group(pos_ap_rows), "neg_ap": _agg_leaf_group(neg_ap_rows),
        "neg_1k": _agg_leaf_group(neg_1k_rows), "neg_resc": _agg_leaf_group(resc_rows),
        "f23_ap": f23_g, "f5_ap": f5_g, "f13_ap": f13_g, "rnd_odd": _agg_leaf_group(rnd_rows),
        "pos_lowz": _agg_leaf_group(pos_lz_rows), "neg_lowz": _agg_leaf_group(neg_lz_rows),
    }
    tot_v = sum(map(lambda g: int(g["exact_viols"]), groups.values()))
    return {
        "L": eff_l, "is_free_depth": bool(eff_l in FREE_DEPTHS_R08),
        "sample_cap": int(max_sample), "n_pos_ap_total": len(pos_ap_all),
        "groups": groups, "exact_viols": tot_v,
    }


@dataclass(frozen=True)
class PadicLteRunPairConfig:
    """Configuration for Round 8 multi-prime valuation & LTE run-pair audits."""

    tree_horizons: Tuple[int, ...] = (8, 10, 12, 13, 14, 15, 16)
    max_sample: int = 256
    seed: int = 42
    include_deep_foils: bool = True
    max_orbit_steps: int = 900


@dataclass(frozen=True)
class PadicLteRunPairReport:
    """Aggregate report emitted by `PadicLteRunPairEngine.run_all`."""

    symbolic: Dict[str, object]
    champion_orbits: Tuple[Dict[str, object], ...]
    foil_orbits: Tuple[Dict[str, object], ...]
    deep_foil_orbits: Tuple[Dict[str, object], ...]
    foil3_controls: Tuple[Dict[str, object], ...]
    foil2_control: Dict[str, object]
    tree_audits: Tuple[Dict[str, object], ...]
    foil2_separated: bool
    exact_viols: int
    collatz_conjecture_closed: bool

    def to_dict(self) -> Dict[str, object]:
        return {
            "symbolic": self.symbolic, "champion_orbits": list(self.champion_orbits),
            "foil_orbits": list(self.foil_orbits), "deep_foil_orbits": list(self.deep_foil_orbits),
            "foil3_controls": list(self.foil3_controls), "foil2_control": self.foil2_control,
            "tree_audits": list(self.tree_audits), "foil2_separated": self.foil2_separated,
            "exact_viols": self.exact_viols, "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class PadicLteRunPairEngine:
    """Orchestrates symbolic, orbit (`L in [6B, 21B]`), & tree (`C_L^{aper}`) audits."""

    @staticmethod
    def run_all(cfg: PadicLteRunPairConfig | None = None) -> PadicLteRunPairReport:
        conf = cfg if cfg is not None else PadicLteRunPairConfig()
        sym_res = PadicLteSymbolicEngine.analyse(horizon_l=8).to_dict()
        champs = tuple(map(lambda pair: orbit_padic_runpair_trace(3, 1, pair[0], max_steps=conf.max_orbit_steps, label=pair[1]), ROUND08_CHAMPIONS))
        foils = tuple(map(lambda spec: orbit_padic_runpair_trace(spec[0], spec[1], spec[2], max_steps=conf.max_orbit_steps, label=spec[3]), ROUND08_CANONICAL_FOILS))
        deep_foils = tuple(map(lambda spec: orbit_padic_runpair_trace(spec[0], spec[1], spec[2], max_steps=conf.max_orbit_steps, label=spec[3]), ROUND08_DEEP_PRIMITIVE_FOILS)) if conf.include_deep_foils else ()
        foil3s = tuple(map(lambda spec: orbit_padic_runpair_trace(spec[0], spec[1], spec[2], max_steps=conf.max_orbit_steps, label=spec[3]), ROUND08_FOIL3_CONTROLS))
        foil2 = orbit_padic_runpair_trace(ROUND08_FOIL2_CONTROL[0], ROUND08_FOIL2_CONTROL[1], ROUND08_FOIL2_CONTROL[2], max_steps=conf.max_orbit_steps, label=ROUND08_FOIL2_CONTROL[3])
        trees = tuple(map(lambda l_v: tree_padic_valuation_audit(l_v, seed=conf.seed, max_sample=conf.max_sample), conf.tree_horizons))
        all_orbs = champs + foils + deep_foils + foil3s + (foil2,)
        tot_viols = (
            int(sym_res["exact_viols"])
            + sum(map(lambda o: int(o["exact_viols"]), all_orbs))
            + sum(map(lambda t: int(t["exact_viols"]), trees))
        )
        return PadicLteRunPairReport(
            symbolic=sym_res, champion_orbits=champs, foil_orbits=foils,
            deep_foil_orbits=deep_foils, foil3_controls=foil3s, foil2_control=foil2,
            tree_audits=trees, foil2_separated=bool(foil2["foil2_within_run_broken"]),
            exact_viols=tot_viols, collatz_conjecture_closed=False,
        )


class PadicLteRunPairAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 8 multi-prime valuation & LTE run-pair chains."""

    def _default_config(self) -> PadicLteRunPairConfig:
        return PadicLteRunPairConfig()

    def _run_engine(self, config: object) -> object:
        return PadicLteRunPairEngine.run_all(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round08_padic_lte_runpairs"


def _triage_group_metric(
    horizon_l: int, pos_tree: ExactAdelicPrunedTree, neg_tree: ExactAdelicPrunedTree,
    null_z: Tuple[int, ...], field: str, lowz_only: bool = False,
) -> TriageMetric:
    mod_l = 1 << horizon_l
    k_exc = max(2, horizon_l // 2)
    w_cap = 1 << k_exc
    de_map = _dp_ep_map(ODD_PRIMES_R08)
    rng = random.Random(42 + 173 * horizon_l)
    not_1l = lambda nd: not all(map(lambda b: b == 1, nd.coord.word_bits))
    not_1k = lambda nd: not all(map(lambda b: b == 1, nd.coord.word_bits[:k_exc]))
    if lowz_only:
        p_pool = tuple(filter(lambda nd: nd.coord.z_address < w_cap, filter(not_1k, pos_tree.leaves)))
        n_pool = tuple(filter(lambda nd: nd.coord.z_address < w_cap, filter(not_1k, neg_tree.leaves)))
    else:
        p_pool = tuple(filter(not_1l, pos_tree.leaves))
        n_pool = tuple(filter(lambda nd: _is_aper_lift(nd.coord.z_address, -1, horizon_l), neg_tree.leaves))
    p_samp = _sample_nodes(p_pool, 160, rng)
    n_samp = _sample_nodes(n_pool, 160, rng)
    z_null = null_z if len(null_z) <= 160 else tuple(rng.sample(list(null_z), 160))
    p_g = _agg_leaf_group(tuple(map(lambda nd: _leaf_chain_stats(nd.coord.z_address, 1, horizon_l, ODD_PRIMES_R08, de_map), p_samp)))
    n_g = _agg_leaf_group(tuple(map(lambda nd: _leaf_chain_stats(nd.coord.z_address, -1, horizon_l, ODD_PRIMES_R08, de_map), n_samp)))
    z_g = _agg_leaf_group(tuple(map(lambda zv: _leaf_chain_stats(zv, 1, horizon_l, ODD_PRIMES_R08, de_map), z_null)))
    r_g = _agg_leaf_group(tuple(map(lambda nd: _leaf_chain_stats((mod_l - nd.coord.z_address) % mod_l, -1, horizon_l, ODD_PRIMES_R08, de_map), p_samp)))
    if field == "xp_plus_lag2":
        pv = float(p_g["xp_mean"]) + float(p_g["lag2_exc"])
        nv = float(n_g["xp_mean"]) + float(n_g["lag2_exc"])
        zv = float(z_g["xp_mean"]) + float(z_g["lag2_exc"])
        rv = float(r_g["xp_mean"]) + float(r_g["lag2_exc"])
    else:
        pv, nv, zv, rv = float(p_g[field]), float(n_g[field]), float(z_g[field]), float(r_g[field])
    viols = int(p_g["exact_viols"]) + int(n_g["exact_viols"]) + int(z_g["exact_viols"]) + int(r_g["exact_viols"])
    return TriageMetric(
        horizon_l=horizon_l, pos_val=pv, neg_val=nv, null_val=zv, abs_collapsed_val=abs(pv),
        detail={"neg_resc": round(rv, 5), "n_pos": int(p_g["n"]), "n_neg": int(n_g["n"]), "exact_viols": viols},
    )


def round08_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return the 3 Round 8 rapid-triage hypothesis specifications."""
    return (
        TriageHypothesisSpec(
            hypothesis_id="R08-VP-HAAR-EXCESS", subwall="C",
            description="Multi-prime q_j bit-density excess over exact Haar-Z_p mean on C_L^{aper}",
            preserves_phase=True, target_direction="maximize_margin",
            eval_fn=lambda l_v, pt, nt, nz: _triage_group_metric(l_v, pt, nt, nz, "vp_exc_q", False),
        ),
        TriageHypothesisSpec(
            hypothesis_id="R08-VP-CROSS-PRIME", subwall="C",
            description="Cross-prime lag-1 + lag-2 h_min=2 non-Haar excess on C_L^{aper}",
            preserves_phase=True, target_direction="maximize_margin",
            eval_fn=lambda l_v, pt, nt, nz: _triage_group_metric(l_v, pt, nt, nz, "xp_plus_lag2", False),
        ),
        TriageHypothesisSpec(
            hypothesis_id="R08-VP-LOWZ-TUBE", subwall="C",
            description="Low-z_L tube (z_L < 2^{floor(L/2)}) P-valuation excess on 1^K-excised C_L^{aper}",
            preserves_phase=True, target_direction="maximize_margin",
            eval_fn=lambda l_v, pt, nt, nz: _triage_group_metric(l_v, pt, nt, nz, "vp_exc_q", True),
        ),
    )


__all__ = [
    "EXC_NEG1_CYCLE", "FREE_DEPTHS_R08", "HAAR_VP_BIT_MEAN", "LEGENDRE_3MOD4_PRIMES",
    "ODD_PRIMES_R08", "PadicLteRunPairAnalyzer", "PadicLteRunPairConfig",
    "PadicLteRunPairEngine", "PadicLteRunPairReport", "PadicLteSymbolicEngine",
    "PadicLteSymbolicResult", "ROUND08_CANONICAL_FOILS", "ROUND08_CHAMPIONS",
    "ROUND08_DEEP_PRIMITIVE_FOILS", "ROUND08_FOIL2_CONTROL", "ROUND08_FOIL3_CONTROLS",
    "orbit_padic_runpair_trace", "padic_lte_prime_table", "round08_triage_specs",
    "tree_padic_valuation_audit", "vp",
]

# APAF Bioinformatics | round08_padic_lte_runpairs.py | Approved | 2026-12-21
