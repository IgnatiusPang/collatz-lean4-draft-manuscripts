"""Reusable Wall 1 Front B coupled-state Krasikov-Lagarias operator and exact Fraction dual verifier."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .models import ShortcutMap
from .real_mellin_krasikov_ops import (
    integer_cycle_residues as _integer_cycle_residues,
    supercrit_small_rat_residues as _supercrit_rat_base,
)
from .wu_target_sieve import detect_orbit_cycle

try:
    from scipy.optimize import linprog as _scipy_linprog  # type: ignore

    HAS_SCIPY: bool = True
except ImportError:
    _scipy_linprog = None
    HAS_SCIPY = False

_NEG_INF: float = -1.0e300
_POS_INF: float = 1.0e300


def _ceil_nth_root_rat(num: int, den: int, n_root: int, denom_cap: int) -> Fraction:
    """Compute a certified rational upper bound `q >= (num / den)^(1 / n_root)` strictly in integers."""
    approx = (float(num) / float(den)) ** (1.0 / float(n_root))
    cand_q = Fraction(approx).limit_denominator(denom_cap)

    def _bump(frac: Fraction, _step: int) -> Fraction:
        if (frac.numerator ** n_root) * den >= num * (frac.denominator ** n_root):
            return frac
        return Fraction(frac.numerator + 1, frac.denominator)

    # First try tiny integer nudges at `denom_cap`, then fall back to exact ceiling integer.
    p_hi = int(math.ceil(approx * float(denom_cap))) + 2
    hi_frac = Fraction(p_hi, denom_cap)
    chosen = cand_q if ((cand_q.numerator ** n_root) * den >= num * (cand_q.denominator ** n_root)) else hi_frac
    return reduce(_bump, range(8), chosen)


def certified_rational_mellin_weights(
    alpha_num: int = 1488,
    alpha_den: int = 1000,
    denom_cap: int = 1000000,
) -> Tuple[Fraction, Fraction, bool]:
    """Return exact `Fraction` upper bounds `(w0_hi, w1_hi, exact_ok)` for `2^(-p/q)` and `(3/2)^(p/q)`."""
    g_val = math.gcd(alpha_num, alpha_den)
    p_val = alpha_num // g_val
    q_val = alpha_den // g_val
    # w0_hi >= 2^(-p/q)  <==>  w0_hi^q * 2^p >= 1
    w0_hi = _ceil_nth_root_rat(1, 1 << p_val, q_val, denom_cap)
    # w1_hi >= (3/2)^(p/q)  <==>  w1_hi^q * 2^p >= 3^p
    w1_hi = _ceil_nth_root_rat(3 ** p_val, 1 << p_val, q_val, denom_cap)
    ok0 = (w0_hi.numerator ** q_val) * (1 << p_val) >= (w0_hi.denominator ** q_val)
    ok1 = (w1_hi.numerator ** q_val) * (1 << p_val) >= (3 ** p_val) * (w1_hi.denominator ** q_val)
    return (w0_hi, w1_hi, bool(ok0 and ok1))


def _supercrit_small_rat_residues(mod_n: int, max_len: int = 6) -> frozenset:
    """Return mod-`3^K` residues of full supercritical `3`-adic rational cycles of period `<= max_len`."""
    return _supercrit_rat_base(mod_n, max_len=max_len, full_orbit=True)


def _excised_mod3_set(mod_n: int, excise_mode: str) -> frozenset:
    if excise_mode == "none":
        return frozenset()
    if excise_mode == "neg1":
        return _integer_cycle_residues(mod_n, (1,))
    if excise_mode == "int_cycles":
        return _integer_cycle_residues(mod_n, (1, 5, 17))
    if excise_mode == "small_rat6":
        return _integer_cycle_residues(mod_n, (1, 5, 17)) | _supercrit_small_rat_residues(mod_n, 6)
    return frozenset()


@dataclass(frozen=True)
class TransferStateSpace:
    """Immutable product state-space specification for coupled Krasikov-Lagarias prepend operators."""

    state_mode: str = "mod3"
    k_mod3: int = 3
    j_mod2: int = 2
    surplus_bins: int = 6
    arch_bands: int = 4
    excise_mode: str = "int_cycles"
    zero_run_lambda: Fraction = Fraction(1, 1)

    @property
    def mod_3k(self) -> int:
        return 3 ** max(1, self.k_mod3)

    @property
    def mod_2j(self) -> int:
        return 1 << max(1, self.j_mod2)


@dataclass(frozen=True)
class CoupledPrependOperator:
    """Immutable directed transition graph for exact real-Mellin prepend analysis on a product space."""

    space: TransferStateSpace
    alpha_num: int
    alpha_den: int
    w0_hi: Fraction
    w1_hi: Fraction
    states: Tuple[Tuple[int, int], ...]
    state_to_idx: Dict[Tuple[int, int], int]
    out_edges: Tuple[Tuple[Tuple[int, int], ...], ...]  # out_edges[u] = ((v, edge_kind), ...): 0=even, 1=odd, 2=odd+onset
    in_edges: Tuple[Tuple[Tuple[int, int], ...], ...]   # in_edges[v]  = ((u, edge_kind), ...)

    def edge_weight_frac(self, edge_kind: int) -> Fraction:
        if edge_kind == 0:
            return self.w0_hi
        if edge_kind == 2:
            return self.w1_hi * self.space.zero_run_lambda
        return self.w1_hi

    @property
    def num_states(self) -> int:
        return len(self.states)

    @property
    def num_edges(self) -> int:
        return sum(map(len, self.out_edges))

    @classmethod
    def build(
        cls,
        space: TransferStateSpace,
        alpha_num: int = 1488,
        alpha_den: int = 1000,
    ) -> "CoupledPrependOperator":
        """Build directed graph for `mod3`, `mod3_mod2`, `mod3_surplus`, or `mod3_arch`."""
        w0_hi, w1_hi, _ = certified_rational_mellin_weights(alpha_num, alpha_den)
        mod3 = space.mod_3k
        step_hi = mod3 // 3
        excised = _excised_mod3_set(mod3, space.excise_mode)
        r3_vals = tuple(filter(lambda r: r not in excised, range(mod3)))
        mode = space.state_mode
        if mode == "mod3":
            aux_vals: Tuple[int, ...] = (0,)
        elif mode == "mod3_mod2":
            aux_vals = tuple(range(space.mod_2j))
        elif mode == "mod3_surplus":
            aux_vals = tuple(range(1, max(2, space.surplus_bins)))
        elif mode == "mod3_arch":
            aux_vals = tuple(range(max(2, space.arch_bands)))
        elif mode == "mod3_fugacity":
            aux_vals = (0, 1)
        elif mode == "mod3_surplus_fugacity":
            aux_vals = tuple(range(2, 2 * max(2, space.surplus_bins)))
        else:
            raise ValueError(f"Unknown state_mode: {mode}")

        states = tuple(chain.from_iterable(map(lambda r3: tuple(map(lambda ax: (r3, ax), aux_vals)), r3_vals)))
        s_to_i = dict(map(lambda pair: (pair[1], pair[0]), enumerate(states)))
        mod2 = space.mod_2j
        inv3_mod2 = pow(3, -1, mod2) if mode == "mod3_mod2" else 1
        # Upper-bound sound surplus steps: 3*(log2(3) - 1) < 2 (3^3 = 27 < 2^5 = 32) or 5*(log2(3) - 1) < 3 (3^5 = 243 < 2^8 = 256).
        s_even, s_odd = (5, 3) if space.surplus_bins >= 10 else (3, 2)
        s_cap = max(s_even + 1, space.surplus_bins - 1)
        a_cap = max(1, space.arch_bands - 1)

        def _out_for_state(st: Tuple[int, int]) -> Tuple[Tuple[int, int], ...]:
            r3, aux = st
            r3_e = (2 * r3) % mod3
            cands: List[Tuple[Tuple[int, int], int]] = []
            # 0-prepend (even step).
            if mode == "mod3":
                e_st: Optional[Tuple[int, int]] = (r3_e, 0)
            elif mode == "mod3_mod2":
                e_st = (r3_e, (2 * aux) % mod2)
            elif mode == "mod3_surplus":
                nxt_s = aux - s_even
                e_st = (r3_e, nxt_s) if nxt_s >= 1 else None
            elif mode == "mod3_fugacity":
                e_st = (r3_e, 0)
            elif mode == "mod3_surplus_fugacity":
                nxt_s = (aux >> 1) - s_even
                e_st = (r3_e, nxt_s * 2) if nxt_s >= 1 else None
            else:
                e_st = (r3_e, aux)
            if e_st is not None and e_st in s_to_i:
                cands.append((e_st, 0))

            # 1-prepend (odd step, requires r3 == 2 mod 3).
            if (r3 % 3) == 2:
                r3_base = ((2 * r3 - 1) // 3) % step_hi
                is_fug = mode in ("mod3_fugacity", "mod3_surplus_fugacity")
                odd_kind = 2 if (is_fug and (aux & 1) == 0) else 1

                def _lift_j(j_idx: int) -> Tuple[Tuple[int, int], ...]:
                    r3_o = r3_base + j_idx * step_hi
                    if mode == "mod3":
                        return ((r3_o, 0),)
                    if mode == "mod3_mod2":
                        r2_o = ((2 * aux - 1) * inv3_mod2) % mod2
                        return ((r3_o, r2_o),)
                    if mode == "mod3_surplus":
                        return ((r3_o, min(s_cap, aux + s_odd)),)
                    if mode == "mod3_fugacity":
                        return ((r3_o, 1),)
                    if mode == "mod3_surplus_fugacity":
                        return ((r3_o, min(s_cap, (aux >> 1) + s_odd) * 2 + 1),)
                    # mod3_arch: j_idx == 0 is zero-wrap (stays in band), j_idx in {1, 2} shifts up.
                    return ((r3_o, min(a_cap, aux + j_idx)),)

                o_raw = tuple(chain.from_iterable(map(_lift_j, (0, 1, 2))))
                o_valid = filter(lambda nxt: nxt in s_to_i, o_raw)
                return tuple(map(lambda p: (s_to_i[p[0]], p[1]), cands)) + tuple(
                    map(lambda nxt: (s_to_i[nxt], odd_kind), o_valid)
                )
            return tuple(map(lambda p: (s_to_i[p[0]], p[1]), cands))

        out_edges = tuple(map(_out_for_state, states))
        n_v = len(states)
        in_lists: List[List[Tuple[int, int]]] = list(map(lambda _i: [], range(n_v)))

        def _populate(acc: int, u_i: int) -> int:
            def _add_e(_a: int, ve: Tuple[int, int]) -> int:
                in_lists[ve[0]].append((u_i, ve[1]))
                return 0

            reduce(_add_e, out_edges[u_i], 0)
            return acc

        reduce(_populate, range(n_v), 0)
        in_edges = tuple(map(tuple, in_lists))
        return cls(
            space=space,
            alpha_num=alpha_num,
            alpha_den=alpha_den,
            w0_hi=w0_hi,
            w1_hi=w1_hi,
            states=states,
            state_to_idx=s_to_i,
            out_edges=out_edges,
            in_edges=in_edges,
        )


@dataclass(frozen=True)
class PhantomCycleWitness:
    """Exact classified extremal Karp cycle extracted from a `CoupledPrependOperator`."""

    period_s: int
    m_ones: int
    word_bits: Tuple[int, ...]
    states_cycle: Tuple[Tuple[int, int], ...]
    mean_weight: float
    exact_fixed_point: Optional[Fraction]
    classification: str

    def to_summary_dict(self) -> Dict[str, object]:
        return {
            "period_s": self.period_s,
            "m_ones": self.m_ones,
            "word_str": "".join(map(str, self.word_bits)),
            "mean_weight": round(self.mean_weight, 6),
            "exact_fixed_point": str(self.exact_fixed_point) if self.exact_fixed_point is not None else None,
            "classification": self.classification,
            "seed_state": self.states_cycle[0] if self.states_cycle else None,
        }


class PhantomCycleClassifier:
    """Classifies exact rational fixed points of Karp extremal cycles under `3x + c`."""

    @staticmethod
    def classify_word(word_bits: Tuple[int, ...], c_val: int = 1) -> Tuple[Optional[Fraction], str]:
        """Compute exact rational fixed point `x_cyc = -c * C_S(w) / (3^m - 2^S)` and classify it."""
        s_len = len(word_bits)
        if s_len == 0:
            return (None, "NON_PERIODIC_PRODUCT_CYCLE")
        m_ones = sum(word_bits)
        pow3_m = 3 ** m_ones
        pow2_s = 1 << s_len

        def _c_step(acc: Tuple[int, int], item: Tuple[int, int]) -> Tuple[int, int]:
            c_acc, _ = acc
            j_idx, b_val = item
            return ((3 * c_acc + (1 << j_idx), 0) if b_val == 1 else (c_acc, 0))

        word_c, _ = reduce(_c_step, enumerate(word_bits), (0, 0))
        denom = pow3_m - pow2_s
        if denom == 0:
            return (None, "NON_PERIODIC_PRODUCT_CYCLE")
        x_cyc = Fraction(-c_val * word_c, denom)
        if x_cyc < 0:
            if x_cyc.denominator == 1:
                return (x_cyc, "NEG_INT_CYCLE")
            return (x_cyc, "NEG_RATIONAL_PHANTOM")
        if x_cyc > 0:
            if denom < 0:
                return (x_cyc, "SUBCRITICAL_POS_PHANTOM")
            return (x_cyc, "REAL_SURVIVOR_THREAT")
        return (x_cyc, "NON_PERIODIC_PRODUCT_CYCLE")


def _karp_max_cycle_mean(op: CoupledPrependOperator) -> Tuple[float, Optional[PhantomCycleWitness]]:
    """Run exact Karp Maximum Cycle Mean in log-space purely functionally (`O(V * E)`)."""
    n_v = op.num_states
    if n_v == 0 or op.num_edges == 0:
        return (0.0, None)
    lw0 = math.log(float(op.w0_hi))
    lw1 = math.log(float(op.w1_hi))
    lw2 = math.log(max(1e-300, float(op.w1_hi * op.space.zero_run_lambda)))
    lws = (lw0, lw1, lw2)
    init_row = tuple(0.0 for _ in range(n_v))
    init_pred = tuple(-1 for _ in range(n_v))

    def _relax_step(
        acc: Tuple[Tuple[Tuple[float, ...], ...], Tuple[Tuple[int, ...], ...]],
        _k: int,
    ) -> Tuple[Tuple[Tuple[float, ...], ...], Tuple[Tuple[int, ...], ...]]:
        dp_hist, pred_hist = acc
        prev_dp = dp_hist[-1]

        def _best_for_v(v_i: int) -> Tuple[float, int]:
            inc = op.in_edges[v_i]
            if not inc:
                return (_NEG_INF, -1)

            def _cand(ue: Tuple[int, int]) -> Tuple[float, int]:
                u_i, e_kind = ue
                base = prev_dp[u_i]
                if base <= _NEG_INF * 0.5:
                    return (_NEG_INF, -1)
                return (base + lws[e_kind], u_i)

            return max(map(_cand, inc), key=lambda p: p[0])

        res = tuple(map(_best_for_v, range(n_v)))
        cur_dp = tuple(map(lambda p: p[0], res))
        cur_pred = tuple(map(lambda p: p[1], res))
        return (dp_hist + (cur_dp,), pred_hist + (cur_pred,))

    dp_hist, pred_hist = reduce(_relax_step, range(n_v), ((init_row,), (init_pred,)))
    dp_n = dp_hist[n_v]

    def _vertex_karp(v_i: int) -> Tuple[float, int]:
        if dp_n[v_i] <= _NEG_INF * 0.5:
            return (_NEG_INF, v_i)

        def _ratio_k(k_i: int) -> float:
            dk = dp_hist[k_i][v_i]
            if dk <= _NEG_INF * 0.5:
                return _NEG_INF
            return (dp_n[v_i] - dk) / float(n_v - k_i)

        return (min(map(_ratio_k, range(n_v))), v_i)

    best_log_mean, best_v = max(map(_vertex_karp, range(n_v)), key=lambda p: p[0])
    if best_log_mean <= _NEG_INF * 0.5:
        return (0.0, None)

    # Backtrack from `(n_v, best_v)` to isolate the first repeated vertex as a simple cycle.
    def _back(acc: Tuple[int, Tuple[int, ...]], step_k: int) -> Tuple[int, Tuple[int, ...]]:
        cur_v, seq = acc
        prv = pred_hist[step_k][cur_v]
        if prv < 0:
            return acc
        return (prv, seq + (prv,))

    _, rev_path = reduce(_back, range(n_v, 0, -1), (best_v, (best_v,)))

    def _find_cycle(
        acc: Tuple[Dict[int, int], Optional[Tuple[int, ...]]],
        item: Tuple[int, int],
    ) -> Tuple[Dict[int, int], Optional[Tuple[int, ...]]]:
        seen, cyc = acc
        if cyc is not None:
            return acc
        idx, v_i = item
        if v_i in seen:
            return (seen, rev_path[seen[v_i] : idx])
        nxt = dict(seen)
        nxt[v_i] = idx
        return (nxt, None)

    _, cyc_rev = reduce(_find_cycle, enumerate(rev_path), ({}, None))
    if not cyc_rev:
        return (math.exp(best_log_mean), None)
    # Reverse to forward prepend order u -> v.
    cyc_fwd = cyc_rev[::-1]
    s_len = len(cyc_fwd)

    def _edge_kind(pos: int) -> int:
        u_i = cyc_fwd[pos]
        v_i = cyc_fwd[(pos + 1) % s_len]
        matches = tuple(filter(lambda ve: ve[0] == v_i, op.out_edges[u_i]))
        return max(map(lambda ve: ve[1], matches), key=lambda ek: lws[ek]) if matches else 0

    prepend_kinds = tuple(map(_edge_kind, range(s_len)))
    prepend_bits = tuple(map(lambda ek: 1 if ek >= 1 else 0, prepend_kinds))
    # Forward Collatz parity word reverses prepend order.
    fwd_word = prepend_bits[::-1]
    m_ones = sum(fwd_word)
    mean_w = math.exp(sum(map(lambda ek: lws[ek], prepend_kinds)) / float(s_len))
    x_fp, cls_label = PhantomCycleClassifier.classify_word(fwd_word, c_val=1)
    witness = PhantomCycleWitness(
        period_s=s_len,
        m_ones=m_ones,
        word_bits=fwd_word,
        states_cycle=tuple(map(lambda i: op.states[i], cyc_fwd)),
        mean_weight=mean_w,
        exact_fixed_point=x_fp,
        classification=cls_label,
    )
    return (mean_w, witness)


def _linear_power_spectral_radius(op: CoupledPrependOperator, n_iters: int = 80) -> float:
    """Estimate linear Perron spectral radius `rho(A)` via normalised power iteration."""
    n_v = op.num_states
    if n_v == 0 or op.num_edges == 0:
        return 0.0
    w0 = float(op.w0_hi)
    w1 = float(op.w1_hi)
    w2 = float(op.w1_hi * op.space.zero_run_lambda)
    ws = (w0, w1, w2)
    init_x = tuple(1.0 / float(n_v) for _ in range(n_v))

    def _step(acc: Tuple[Tuple[float, ...], float], _it: int) -> Tuple[Tuple[float, ...], float]:
        cur_x, _ = acc
        nxt_raw = tuple(
            map(
                lambda u_i: sum(map(lambda ve: ws[ve[1]] * cur_x[ve[0]], op.out_edges[u_i])),
                range(n_v),
            )
        )
        norm = max(nxt_raw) if nxt_raw else 0.0
        if norm <= 1e-30:
            return (tuple(0.0 for _ in range(n_v)), 0.0)
        return (tuple(map(lambda val: val / norm, nxt_raw)), norm)

    _, lam = reduce(_step, range(n_iters), (init_x, 1.0))
    return lam


class ExactDualVerifier:
    """Exact `Fraction` linear super-invariant verifier `(A u)_v <= rho_cert * u_v` (zero float trust)."""

    @staticmethod
    def compute_candidate_potential(
        op: CoupledPrependOperator,
        rho_target: float,
        denom_cap: int = 1000000,
        use_scipy: bool = False,
    ) -> Tuple[Fraction, ...]:
        """Compute strictly positive rational candidate potential `u_v > 0` via power iteration or SciPy."""
        n_v = op.num_states
        if n_v == 0:
            return ()
        if use_scipy and HAS_SCIPY and _scipy_linprog is not None:
            # Optional LP acceleration kept purely advisory; exact verification always runs in Fraction.
            _ = rho_target
        w0 = float(op.w0_hi)
        w1 = float(op.w1_hi)
        w2 = float(op.w1_hi * op.space.zero_run_lambda)
        ws = (w0, w1, w2)
        init_x = tuple(1.0 for _ in range(n_v))

        def _pow_step(cur_x: Tuple[float, ...], _it: int) -> Tuple[float, ...]:
            nxt = tuple(
                map(
                    lambda u_i: sum(
                        map(lambda ve: ws[ve[1]] * cur_x[ve[0]], op.out_edges[u_i])
                    )
                    + 1e-6,
                    range(n_v),
                )
            )
            mx = max(nxt) if nxt else 1.0
            return tuple(map(lambda v: v / mx, nxt))

        x_float = reduce(_pow_step, range(80), init_x)
        return tuple(
            map(lambda v: max(Fraction(1, denom_cap), Fraction(v).limit_denominator(denom_cap)), x_float)
        )

    @staticmethod
    def verify_exact_superinvariant(
        op: CoupledPrependOperator,
        potential_u: Tuple[Fraction, ...],
        rho_cert: Fraction,
    ) -> Dict[str, object]:
        """Verify strictly in exact `Fraction` arithmetic that `u_v > 0` and `(A u)_v <= rho_cert * u_v`."""
        n_v = op.num_states
        if n_v == 0 or len(potential_u) != n_v:
            return {
                "certified": False,
                "reason": "empty_or_mismatched_potential",
                "exact_rho_bound": None,
                "max_slack_violation": None,
                "worst_state": None,
                "lean_certificate_payload": None,
            }
        pos_ok = all(map(lambda u_v: u_v > 0, potential_u))
        if not pos_ok:
            return {
                "certified": False,
                "reason": "non_positive_potential",
                "exact_rho_bound": None,
                "max_slack_violation": None,
                "worst_state": None,
                "lean_certificate_payload": None,
            }
        w0 = op.w0_hi
        w1 = op.w1_hi
        w2 = op.w1_hi * op.space.zero_run_lambda
        ws = (w0, w1, w2)

        def _row_check(u_i: int) -> Tuple[Fraction, Fraction, int]:
            lhs = sum(
                map(lambda ve: ws[ve[1]] * potential_u[ve[0]], op.out_edges[u_i]),
                Fraction(0, 1),
            )
            ratio = lhs / potential_u[u_i]
            slack = lhs - rho_cert * potential_u[u_i]
            return (ratio, slack, u_i)

        checks = tuple(map(_row_check, range(n_v)))
        max_ratio, _sl_r, worst_r_idx = max(checks, key=lambda t: t[0])
        max_slack = max(map(lambda t: t[1], checks))
        certified = max_slack <= 0
        lean_payload: Optional[Dict[str, object]] = None
        if certified and max_ratio < 1:
            lean_payload = {
                "state_mode": op.space.state_mode,
                "k_mod3": op.space.k_mod3,
                "rho_num": max_ratio.numerator,
                "rho_den": max_ratio.denominator,
                "w0_num": w0.numerator,
                "w0_den": w0.denominator,
                "w1_num": w1.numerator,
                "w1_den": w1.denominator,
                "n_states": n_v,
            }
        return {
            "certified": certified,
            "reason": "exact_fraction_verified" if certified else "slack_violation",
            "exact_rho_bound": max_ratio,
            "exact_rho_float": round(float(max_ratio), 8),
            "rho_cert_float": round(float(rho_cert), 8),
            "max_slack_violation": max_slack,
            "worst_state": op.states[worst_r_idx],
            "lean_certificate_payload": lean_payload,
        }


def run_coupled_dual_benchmark(
    state_modes: Sequence[str] = ("mod3", "mod3_mod2", "mod3_surplus", "mod3_arch"),
    k_mod3: int = 3,
    j_mod2: int = 2,
    surplus_bins: int = 6,
    arch_bands: int = 4,
    alpha_num: int = 1488,
    alpha_den: int = 1000,
    excise_mode: str = "int_cycles",
) -> Dict[str, object]:
    """Compare Karp phantom cycles and exact `Fraction` dual bounds across coupled state spaces."""
    w0_hi, w1_hi, weights_ok = certified_rational_mellin_weights(alpha_num, alpha_den)

    def _run_mode(mode: str) -> Dict[str, object]:
        space = TransferStateSpace(
            state_mode=mode,
            k_mod3=k_mod3,
            j_mod2=j_mod2,
            surplus_bins=surplus_bins,
            arch_bands=arch_bands,
            excise_mode=excise_mode,
        )
        op = CoupledPrependOperator.build(space, alpha_num=alpha_num, alpha_den=alpha_den)
        karp_rho, witness = _karp_max_cycle_mean(op)
        lin_rho = _linear_power_spectral_radius(op, n_iters=60)
        pot = ExactDualVerifier.compute_candidate_potential(op, rho_target=max(lin_rho, 1e-6))
        cert_tight = ExactDualVerifier.verify_exact_superinvariant(
            op,
            pot,
            Fraction(max(1e-6, lin_rho * 1.0001)).limit_denominator(1000000),
        )
        exact_rho_frac = cert_tight["exact_rho_bound"]
        cert_exact = (
            ExactDualVerifier.verify_exact_superinvariant(op, pot, exact_rho_frac)
            if isinstance(exact_rho_frac, Fraction)
            else cert_tight
        )
        # Adversarial perturbation check: tightening by 1e-12 must fail certification.
        pert_rejected = True
        if isinstance(exact_rho_frac, Fraction):
            pert_res = ExactDualVerifier.verify_exact_superinvariant(
                op,
                pot,
                exact_rho_frac - Fraction(1, 10 ** 12),
            )
            pert_rejected = not bool(pert_res["certified"])
        return {
            "state_mode": mode,
            "n_states": op.num_states,
            "n_edges": op.num_edges,
            "karp_rho": round(karp_rho, 6),
            "linear_rho_est": round(lin_rho, 6),
            "exact_rho_bound": cert_exact["exact_rho_float"],
            "exact_certified": bool(cert_exact["certified"]),
            "contraction_lt_1": bool(isinstance(exact_rho_frac, Fraction) and exact_rho_frac < 1),
            "perturbation_rejected": pert_rejected,
            "worst_state": cert_exact["worst_state"],
            "witness": witness.to_summary_dict() if witness is not None else None,
        }

    rows = tuple(map(_run_mode, state_modes))
    return {
        "has_scipy": HAS_SCIPY,
        "alpha": f"{alpha_num}/{alpha_den}",
        "w0_hi": str(w0_hi),
        "w1_hi": str(w1_hi),
        "weights_certified": weights_ok,
        "k_mod3": k_mod3,
        "excise_mode": excise_mode,
        "rows": rows,
        "any_contraction_lt_1": any(map(lambda r: bool(r["contraction_lt_1"]), rows)),
    }


@dataclass(frozen=True)
class KrasikovDualWorkbenchAnalyzer:
    """Frozen OOP facade for coupled Krasikov-Lagarias dual analysis and exact `Fraction` certification."""

    alpha_num: int = 1488
    alpha_den: int = 1000

    def certified_weights(self) -> Tuple[Fraction, Fraction, bool]:
        return certified_rational_mellin_weights(self.alpha_num, self.alpha_den)

    def build_operator(self, space: TransferStateSpace) -> CoupledPrependOperator:
        return CoupledPrependOperator.build(space, alpha_num=self.alpha_num, alpha_den=self.alpha_den)

    def karp_cycle(self, op: CoupledPrependOperator) -> Tuple[float, Optional[PhantomCycleWitness]]:
        return _karp_max_cycle_mean(op)

    def verify_dual(
        self,
        op: CoupledPrependOperator,
        rho_target: float = 1.0,
    ) -> Dict[str, object]:
        pot = ExactDualVerifier.compute_candidate_potential(op, rho_target=rho_target)
        probe = ExactDualVerifier.verify_exact_superinvariant(
            op,
            pot,
            Fraction(rho_target).limit_denominator(1000000),
        )
        return probe

    def benchmark(
        self,
        state_modes: Sequence[str] = ("mod3", "mod3_mod2", "mod3_surplus", "mod3_arch"),
        k_mod3: int = 3,
        j_mod2: int = 2,
        surplus_bins: int = 6,
        arch_bands: int = 4,
        excise_mode: str = "int_cycles",
    ) -> Dict[str, object]:
        return run_coupled_dual_benchmark(
            state_modes=state_modes,
            k_mod3=k_mod3,
            j_mod2=j_mod2,
            surplus_bins=surplus_bins,
            arch_bands=arch_bands,
            alpha_num=self.alpha_num,
            alpha_den=self.alpha_den,
            excise_mode=excise_mode,
        )

    def fugacity_sweep(
        self,
        k_values: Sequence[int] = (3, 4, 5, 6),
        lambdas: Sequence[Fraction] = (
            Fraction(1, 1),
            Fraction(1, 2),
            Fraction(1, 5),
            Fraction(1, 10),
            Fraction(1, 100),
        ),
        state_modes: Sequence[str] = ("mod3_fugacity", "mod3_surplus_fugacity"),
        excise_modes: Sequence[str] = ("neg1", "int_cycles"),
        surplus_bins: int = 8,
    ) -> Dict[str, object]:
        """Sweep zero-run fugacity `lambda` across `mod 3^K` state spaces to test phantom cycle survival."""
        configs = tuple(
            chain.from_iterable(
                map(
                    lambda md: chain.from_iterable(
                        map(
                            lambda ex: chain.from_iterable(
                                map(
                                    lambda kv: map(lambda lm: (md, ex, kv, lm), lambdas),
                                    k_values,
                                )
                            ),
                            excise_modes,
                        )
                    ),
                    state_modes,
                )
            )
        )

        def _eval_one(cfg: Tuple[str, str, int, Fraction]) -> Dict[str, object]:
            mode, ex_mode, k_v, lam = cfg
            space = TransferStateSpace(
                state_mode=mode,
                k_mod3=k_v,
                surplus_bins=surplus_bins,
                excise_mode=ex_mode,
                zero_run_lambda=lam,
            )
            op = self.build_operator(space)
            karp_rho, witness = self.karp_cycle(op)
            return {
                "state_mode": mode,
                "excise_mode": ex_mode,
                "k_mod3": k_v,
                "lambda": str(lam),
                "n_states": op.num_states,
                "karp_rho": round(karp_rho, 6),
                "lt_1": karp_rho < 1.0,
                "witness": witness.to_summary_dict() if witness is not None else None,
            }

        rows = tuple(map(_eval_one, configs))
        return {
            "alpha": f"{self.alpha_num}/{self.alpha_den}",
            "n_configs": len(rows),
            "rows": rows,
            "min_karp_rho": min(map(lambda r: float(r["karp_rho"]), rows)) if rows else 0.0,
            "max_karp_rho": max(map(lambda r: float(r["karp_rho"]), rows)) if rows else 0.0,
        }


__all__ = [
    "CoupledPrependOperator",
    "ExactDualVerifier",
    "HAS_SCIPY",
    "KrasikovDualWorkbenchAnalyzer",
    "PhantomCycleClassifier",
    "PhantomCycleWitness",
    "TransferStateSpace",
    "certified_rational_mellin_weights",
    "run_coupled_dual_benchmark",
]

# APAF Bioinformatics | krasikov_dual_workbench.py | Approved | 2026-12-19
