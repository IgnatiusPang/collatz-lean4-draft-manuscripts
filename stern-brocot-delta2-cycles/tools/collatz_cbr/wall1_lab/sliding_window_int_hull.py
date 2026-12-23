"""Overnight W02 analyser: critical sliding-window integer-hull horizon `K >= B`.

Tests whether exact coupled sliding-window integer convex hulls `[t, t + K]` close at
`K_crit(B) = B + O(1)` (finite-cliff handle) or suffer small-`B` simplex memorisation
followed by `K = B` bit-swap escape at `B >= 8` and `O(W_t * 4^K)` carry-transducer growth.

Zero imperative loops, Python 3.9.6-safe, `HAS_SCIPY`-guarded.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

from .algebraic_sos_pb_proof_ops import known_cycle_poles
from .models import ShortcutMap
from .overnight_common import FloatRow, rows_to_csc
from .round_triage_common import BaseRoundTriageAnalyzer
from .sliding_window_int_hull_ops import (
    HAS_SCIPY,
    WindowVert,
    build_window_vertex as _build_window_vertex,
    enumerate_x_from_mask as _enumerate_x_from_mask,
    m_req_strict_ballot as _m_req,
    valid_m_range_for_x as _valid_m_range_for_x,
    find_bitswap_phantom_on_widened,
    solve_sliding_hull_lp_exact,
    verify_orbit_satisfies_sliding_hull,
)

try:
    from scipy.optimize import linprog as _scipy_linprog
except Exception:
    _scipy_linprog = None  # type: ignore[assignment]

__all__ = (
    "DEFAULT_UNSAT_CASES",
    "DEFAULT_SAT_CONTROLS",
    "SlidingWindowIntHullAnalyzer",
    "SlidingWindowIntHullConfig",
    "SlidingWindowIntHullEngine",
    "audit_k_equals_b_escape_scaling",
    "cone_survivors_exact",
)

# (name, a_val, c_val, bits_b, horizon_l, excise_cycles, dyadic_shell)
_CaseSpec = Tuple[str, int, int, int, int, bool, bool]

_EXTRA_EXCISED_POLES: Dict[Tuple[int, int], FrozenSet[int]] = {
    # Period-27 3x+5 cycle entered by x_0 = 123 -> 187 -> ... -> 187 (omitted from legacy set).
    (3, 5): frozenset((123, 187)),
}

_DYADIC_3X1_ESCAPE_SPECS: Tuple[Tuple[int, int], ...] = (
    (5, 59), (6, 54), (7, 51), (8, 40), (9, 40), (10, 81),
)

DEFAULT_UNSAT_CASES: Tuple[_CaseSpec, ...] = (
    ("3x+1", 3, 1, 3, 7, False, False),
    ("3x+1", 3, 1, 4, 7, False, False),
    ("3x+1", 3, 1, 5, 59, False, True),
    ("3x+1", 3, 1, 6, 54, False, True),
    ("3x+1", 3, 1, 7, 51, False, True),
    ("3x-1_exc", 3, -1, 3, 2, True, False),
    ("3x-1_exc", 3, -1, 4, 5, True, False),
    ("3x-1_exc", 3, -1, 5, 10, True, False),
    ("3x-1_exc", 3, -1, 6, 12, True, False),
    ("3x-1_exc", 3, -1, 7, 18, True, False),
    ("3x+5_exc", 3, 5, 3, 5, True, False),
    ("3x+5_exc", 3, 5, 4, 5, True, False),
    ("3x+5_exc", 3, 5, 5, 13, True, False),
    ("3x+5_exc", 3, 5, 6, 13, True, False),
    ("3x+5_exc", 3, 5, 7, 27, True, False),
    ("5x+1", 5, 1, 3, 7, False, False),
    ("5x+1", 5, 1, 4, 27, False, True),
    ("5x+1", 5, 1, 5, 24, False, True),
    ("5x+1", 5, 1, 6, 15, False, True),
    ("5x+1", 5, 1, 7, 27, False, True),
)

DEFAULT_SAT_CONTROLS: Tuple[_CaseSpec, ...] = (
    ("3x-1_raw", 3, -1, 4, 7, False, False),
    ("3x-1_raw", 3, -1, 5, 10, False, False),
    ("3x+5_raw", 3, 5, 5, 13, False, False),
    ("3x+1_sat", 3, 1, 4, 6, False, False),
    ("3x+1_sat", 3, 1, 5, 10, False, False),
)


@dataclass(frozen=True)
class SlidingWindowIntHullConfig:
    """Configuration for `SlidingWindowIntHullAnalyzer` (Python 3.9.6-safe; no `slots=True`)."""

    max_b: int = 7
    time_limit: float = 8.0
    max_free_bits: int = 10
    max_verts_per_window: int = 3000
    max_total_vars: int = 12000
    maps: Tuple[str, ...] = ("3x+1", "3x-1_exc", "3x+5_exc", "5x+1")
    include_sat_controls: bool = True
    include_escape_audit: bool = True


def _k_schedule(bits_b: int, horizon_l: int) -> Tuple[int, ...]:
    """Return sorted distinct `K` values spanning `max(1, B - 2)..min(L, 4B)`."""
    hi_k = min(horizon_l, 4 * bits_b)
    base = (
        max(1, bits_b - 2), max(1, bits_b - 1), bits_b,
        bits_b + 1, bits_b + 2, bits_b + 3,
        2 * bits_b, 3 * bits_b, hi_k,
    )
    return tuple(sorted(frozenset(filter(lambda k: 1 <= k <= hi_k, base))))


def _is_unsat_status(status: str) -> bool:
    return status in ("UNSAT_SUBCUBE", "UNSAT_EXACT_LP_FARKAS", "UNSAT_EMPTY_WINDOW")


def _is_sat_status(status: str) -> bool:
    return status in ("SAT_EXACT_LP", "SAT_POOL_PHANTOM")


def _extra_poles_for(a_val: int, c_val: int, excise: bool) -> FrozenSet[int]:
    return _EXTRA_EXCISED_POLES.get((a_val, c_val), frozenset()) if excise else frozenset()


def _cone_survivors_exact(
    a_val: int, c_val: int, bits_b: int, horizon_l: int,
    excise: bool, dyadic: bool, extra_poles: FrozenSet[int],
) -> Tuple[int, ...]:
    """Exact survivor list matching `known_cycle_poles | extra_poles`."""
    smap = ShortcutMap(a_val, c_val)
    poles = (frozenset(known_cycle_poles(a_val, c_val)) | extra_poles) if excise else frozenset()
    lo = ((1 << (bits_b - 1)) + 1) if dyadic else 1

    def _surv(x0: int) -> bool:
        if excise and x0 in poles:
            return False

        def _st(acc: Tuple[int, int, FrozenSet[int], bool], t_step: int) -> Tuple[int, int, FrozenSet[int], bool]:
            xc, mc, seen, ok = acc
            if not ok:
                return acc
            xn, mn = smap.step(xc), mc + (xc & 1)
            if xn <= 0 or mn < _m_req(t_step):
                return (xn, mn, seen, False)
            if excise and (xn in poles or xn in seen):
                return (xn, mn, seen, False)
            return (xn, mn, seen | frozenset((xn,)), True)

        return bool(reduce(_st, range(1, horizon_l + 1), (x0, 0, frozenset((x0,)), True))[3])

    return tuple(filter(_surv, range(lo, 1 << bits_b, 2)))


cone_survivors_exact = _cone_survivors_exact


def _build_pair_coupling_rows(
    s_verts: Sequence[WindowVert], w_verts: Sequence[WindowVert], t_step: int, k_len: int,
) -> Tuple[FloatRow, ...]:
    """Build exact simplex + bit + unary-ballot equality rows coupling `S` (`W_{t-1}`) to `W_t`."""
    n_s, n_w = len(s_verts), len(w_verts)
    simplex: Tuple[FloatRow, ...] = (
        (list(map(lambda i: (i, 1.0), range(n_s))), 1.0),
        (list(map(lambda i: (n_s + i, 1.0), range(n_w))), 1.0),
    )

    def _step_rows(j: int) -> Tuple[FloatRow, ...]:
        s_abs = t_step + j
        mx = max(max(map(lambda v: v[0][j + 1], s_verts)), max(map(lambda v: v[0][j], w_verts)))
        bits = map(
            lambda b: (
                list(map(lambda iv: (iv[0], 1.0), filter(lambda iv: (iv[1][0][j + 1] >> b) & 1, enumerate(s_verts))))
                + list(map(lambda iv: (n_s + iv[0], -1.0), filter(lambda iv: (iv[1][0][j] >> b) & 1, enumerate(w_verts)))),
                0.0,
            ),
            range(max(1, mx.bit_length())),
        )
        unary = map(
            lambda k: (
                list(map(lambda iv: (iv[0], 1.0), filter(lambda iv: iv[1][1][j + 1] >= k, enumerate(s_verts))))
                + list(map(lambda iv: (n_s + iv[0], -1.0), filter(lambda iv: iv[1][1][j] >= k, enumerate(w_verts)))),
                0.0,
            ),
            range(_m_req(s_abs) + 1, s_abs + 1),
        )
        return tuple(filter(lambda r: 0 < len(r[0]) < n_s + n_w, chain(bits, unary)))

    return simplex + tuple(chain.from_iterable(map(_step_rows, range(k_len))))


def _enumerate_subcube_w(
    smap: ShortcutMap, s_verts: Sequence[WindowVert], t_step: int, k_len: int, max_free_bits: int,
) -> Tuple[str, Tuple[WindowVert, ...], int]:
    """Enumerate all valid `W_t` vertices inside the exact sound bit-only subcube of `S`."""
    xs_t = tuple(map(lambda v: v[0][1], s_verts))
    ms_t = tuple(map(lambda v: v[1][1], s_verts))
    and_m = reduce(lambda a, x: a & x, xs_t, xs_t[0])
    or_m = reduce(lambda a, x: a | x, xs_t, 0)
    n_free = bin(or_m & ~and_m).count("1")
    if n_free > max_free_bits:
        return ("WIDENED", (), n_free)
    m_lo, m_hi = min(ms_t), max(ms_t)
    cands = _enumerate_x_from_mask((and_m, or_m, max(1, and_m), or_m, m_lo, m_hi), False, frozenset(), False)

    def _expand(acc: List[WindowVert], x0: int) -> List[WindowVert]:
        info = _valid_m_range_for_x(smap, t_step, k_len, x0, m_lo, m_hi, frozenset(), False)
        if info is None:
            return acc
        built = filter(
            lambda v: v is not None,
            map(lambda m0: _build_window_vertex(smap, t_step, k_len, x0, m0, frozenset(), False), range(info[2], info[3] + 1)),
        )
        acc.extend(built)  # type: ignore[arg-type]
        return acc

    return ("OK", tuple(reduce(_expand, cands, [])), n_free)


def _surv_len_from(smap: ShortcutMap, x0: int, m0: int, t0: int, max_l: int) -> int:
    def _st(acc: Tuple[int, int, int, bool], t_step: int) -> Tuple[int, int, int, bool]:
        xc, mc, best, ok = acc
        if not ok:
            return acc
        xn, mn = smap.step(xc), mc + (xc & 1)
        if xn <= 0 or mn < _m_req(t_step):
            return (xn, mn, best, False)
        return (xn, mn, t_step, True)

    return int(reduce(_st, range(t0 + 1, max_l + 1), (x0, m0, t0, True))[2])


def audit_k_equals_b_escape_scaling(
    max_escape_b: int = 10,
    time_limit: float = 5.0,
    max_free_bits: int = 13,
    max_t: int = 6,
) -> Dict[str, object]:
    """Audit `3x+1` dyadic `K = B` bit-swap escape scaling across `B = 5..min(max_escape_b, 10)`."""
    if not HAS_SCIPY or _scipy_linprog is None:
        return {"has_scipy": False, "rows": [], "b_ge_8_escaped": False, "b10_t5_jump": None}
    smap = ShortcutMap(3, 1)
    opts = {"time_limit": float(time_limit)}
    specs = tuple(filter(lambda p: 5 <= p[0] <= min(max_escape_b, 10), _DYADIC_3X1_ESCAPE_SPECS))

    def _audit_one(bp: Tuple[int, int]) -> Dict[str, object]:
        bits_b, horizon_l = bp
        k_len = bits_b
        s_init = tuple(
            filter(
                lambda v: v is not None,
                map(lambda x0: _build_window_vertex(smap, 0, k_len, x0, 0, frozenset(), False), range((1 << (bits_b - 1)) + 1, 1 << bits_b, 2)),
            )
        )

        def _step_t(
            acc: Tuple[Tuple[WindowVert, ...], str, Optional[int], float, int, int],
            t_step: int,
        ) -> Tuple[Tuple[WindowVert, ...], str, Optional[int], float, int, int]:
            s_cur, status, esc_t, esc_mass, n_s_out, n_w_out = acc
            if status != "SCANNING" or not s_cur:
                return acc
            st_w, w_verts, nf = _enumerate_subcube_w(smap, s_cur, t_step, k_len, max_free_bits)
            if st_w == "WIDENED":
                return (s_cur, f"WIDENED_NF{nf}", t_step, 0.0, len(s_cur), 0)
            if not w_verts:
                return ((), "UNSAT_EMPTY", t_step, 0.0, len(s_cur), 0)
            s_tails = frozenset(map(lambda v: (v[0][1:], v[1][1:]), s_cur))
            non_cont = tuple(filter(lambda i: (w_verts[i][0][:-1], w_verts[i][1][:-1]) not in s_tails, range(len(w_verts))))
            if non_cont:
                eq_rows = _build_pair_coupling_rows(s_cur, w_verts, t_step, k_len)
                n_s, n_w = len(s_cur), len(w_verts)
                a_eq = rows_to_csc(eq_rows, n_s + n_w)
                b_eq = list(map(lambda r: r[1], eq_rows))
                c_esc = [0.0] * (n_s + n_w)
                tuple(map(lambda i: c_esc.__setitem__(n_s + i, -1.0), non_cont))
                r_esc = _scipy_linprog(c=c_esc, A_eq=a_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs", options=opts)
                if r_esc.status == 0 and -float(r_esc.fun) > 1e-6:
                    return (s_cur, "ESCAPED", t_step, round(-float(r_esc.fun), 4), n_s, n_w)
            s_nxt = tuple(filter(lambda v: (v[0][:-1], v[1][:-1]) in s_tails, w_verts))
            return (s_nxt, "SCANNING", None, 0.0, len(s_nxt), len(w_verts))

        _sf, st, esc_t, esc_mass, n_s, n_w = reduce(_step_t, range(1, min(max_t, horizon_l - k_len) + 1), (s_init, "SCANNING", None, 0.0, len(s_init), 0))  # type: ignore[arg-type]
        return {
            "bits_b": bits_b, "horizon_l": horizon_l, "window_k": k_len,
            "s0_count": len(s_init), "status": "NO_ESC_IN_CAP" if st == "SCANNING" else st,
            "escaped_t": esc_t, "esc_mass": esc_mass, "n_s": n_s, "n_w": n_w,
        }

    rows = tuple(map(_audit_one, specs))
    b10_jump: Optional[Dict[str, object]] = None
    if max_escape_b >= 10:
        s5_init = tuple(
            filter(
                lambda v: v is not None,
                map(lambda x0: _build_window_vertex(smap, 0, 10, x0, 0, frozenset(), False), range(513, 1024, 2)),
            )
        )
        s5 = reduce(
            lambda cur, t_s: tuple(filter(lambda v: v is not None, map(lambda v0: _build_window_vertex(smap, t_s, 10, v0[0][1], v0[1][1], frozenset(), False), cur))),  # type: ignore[arg-type]
            range(1, 5), s5_init,  # type: ignore[arg-type]
        )
        st5, w5, _nf5 = _enumerate_subcube_w(smap, s5, 5, 10, max_free_bits)
        if st5 == "OK" and w5:
            eq5 = _build_pair_coupling_rows(s5, w5, 5, 10)
            n_s5, n_w5 = len(s5), len(w5)
            a5, b5 = rows_to_csc(eq5, n_s5 + n_w5), list(map(lambda r: r[1], eq5))
            surv_lens = tuple(map(lambda v: _surv_len_from(smap, v[0][0], v[1][0], 5, 81), w5))

            def _max_mass(thresh: int) -> float:
                c_v = [0.0] * (n_s5 + n_w5)
                tuple(map(lambda i: c_v.__setitem__(n_s5 + i, -1.0) if surv_lens[i] >= thresh else None, range(n_w5)))
                rr = _scipy_linprog(c=c_v, A_eq=a5, b_eq=b5, bounds=(0.0, 1.0), method="highs", options=opts)
                return round(-float(rr.fun), 4) if rr.status == 0 else -1.0

            b10_jump = {"t_step": 5, "n_s": n_s5, "n_w": n_w5, "max_mass_surv_ge_70": _max_mass(70), "max_mass_surv_ge_81": _max_mass(81)}

    b_ge_8_esc = any(map(lambda r: int(r["bits_b"]) >= 8 and r["status"] == "ESCAPED" and float(r["esc_mass"]) >= 0.99, rows))  # type: ignore[arg-type]
    return {"has_scipy": True, "rows": list(rows), "b_ge_8_escaped": b_ge_8_esc, "b10_t5_jump": b10_jump}


class SlidingWindowIntHullEngine:
    """Runs the exact `B = 3..max_b` sliding-window integer-hull matrix, `SAT` controls, and `K = B` escape audit."""

    def __init__(self, config: Optional[SlidingWindowIntHullConfig] = None) -> None:
        self._cfg = config if config is not None else SlidingWindowIntHullConfig()

    def _run_case(self, spec: _CaseSpec, is_sat_control: bool) -> Dict[str, object]:
        name, a_val, c_val, bits_b, horizon_l, excise, dyadic = spec
        cfg, x_poles = self._cfg, _extra_poles_for(a_val, c_val, excise)
        ks = _k_schedule(bits_b, horizon_l)
        survs = _cone_survivors_exact(a_val, c_val, bits_b, horizon_l, excise, dyadic, x_poles)
        sound_viols = (
            sum(map(lambda k: verify_orbit_satisfies_sliding_hull(a_val, c_val, horizon_l, k, survs[0], excise_cycles=excise, extra_poles=x_poles), ks))
            if (is_sat_control and survs) else 0
        )

        def _eval_k(k_val: int) -> Dict[str, object]:
            res = solve_sliding_hull_lp_exact(
                a_val, c_val, bits_b, horizon_l, k_val,
                excise_cycles=excise, dyadic_shell=dyadic,
                max_free_bits=cfg.max_free_bits, max_verts_per_window=cfg.max_verts_per_window,
                max_total_vars=cfg.max_total_vars, time_limit=cfg.time_limit, extra_poles=x_poles,
            )
            if res["status"] in ("UNKNOWN_WIDENED", "UNKNOWN_VERT_CAP"):
                pool_res = find_bitswap_phantom_on_widened(
                    a_val, c_val, bits_b, horizon_l, k_val,
                    excise_cycles=excise, dyadic_shell=dyadic,
                    time_limit=min(cfg.time_limit, 8.0), extra_poles=x_poles,
                )
                if pool_res["status"] == "SAT_POOL_PHANTOM":
                    res["status"] = "SAT_POOL_PHANTOM"
                    res["n_bitswap_events"] = pool_res.get("n_bitswap_events", 0)
                    res["bitswap_events"] = pool_res.get("bitswap_events", ())
                    res["pool_n_vars"] = pool_res.get("n_vars", 0)
            return {
                "window_k": k_val, "status": res["status"], "unsat_t": res.get("unsat_t"),
                "n_vars": res.get("n_vars", 0), "n_eq": res.get("n_eq", 0),
                "farkas_ok": res.get("farkas_ok", False), "farkas_gap": res.get("farkas_gap", ""),
                "max_free_bits_seen": res.get("max_free_bits_seen", 0),
                "n_bitswap_events": res.get("n_bitswap_events", 0),
                "bitswap_events": res.get("bitswap_events", ()),
                "elapsed_s": res.get("elapsed_s", 0.0),
            }

        k_rows = tuple(map(_eval_k, ks))
        unsat_ks = tuple(map(lambda r: int(r["window_k"]), filter(lambda r: _is_unsat_status(str(r["status"])), k_rows)))  # type: ignore[arg-type]
        sat_ks = tuple(map(lambda r: int(r["window_k"]), filter(lambda r: _is_sat_status(str(r["status"])), k_rows)))  # type: ignore[arg-type]
        k_crit = min(unsat_ks) if unsat_ks else None
        false_refute = int(is_sat_control and (len(unsat_ks) > 0 or sound_viols > 0))
        return {
            "map": name, "a_val": a_val, "c_val": c_val, "bits_b": bits_b, "horizon_l": horizon_l,
            "excise_cycles": excise, "dyadic_shell": dyadic, "is_sat_control": is_sat_control,
            "extra_poles": sorted(x_poles), "exact_survivors": len(survs), "sound_viols": sound_viols,
            "false_refute": false_refute, "k_schedule": list(ks), "k_crit": k_crit,
            "k_crit_minus_b": (k_crit - bits_b) if k_crit is not None else None,
            "k_crit_over_l": round(k_crit / float(horizon_l), 4) if k_crit is not None else None,
            "sat_ks": list(sat_ks), "unsat_ks": list(unsat_ks), "k_results": list(k_rows),
        }

    def run(self) -> Dict[str, object]:
        cfg = self._cfg
        allowed = frozenset(cfg.maps)
        unsat_rows = tuple(map(lambda s: self._run_case(s, False), filter(lambda s: s[0] in allowed and s[3] <= cfg.max_b, DEFAULT_UNSAT_CASES)))
        sat_rows = tuple(map(lambda s: self._run_case(s, True), filter(lambda s: s[3] <= cfg.max_b, DEFAULT_SAT_CONTROLS))) if cfg.include_sat_controls else ()
        pos_rows = tuple(filter(lambda r: r["map"] == "3x+1", unsat_rows))
        pos_gaps = tuple(map(lambda r: r["k_crit_minus_b"], pos_rows))
        finite_cliff_ok = bool(pos_rows) and all(map(lambda g: g is not None and int(g) <= 2, pos_gaps))  # type: ignore[arg-type]
        escape_audit = audit_k_equals_b_escape_scaling(max_escape_b=10, time_limit=min(cfg.time_limit, 5.0)) if (cfg.include_escape_audit and cfg.max_b >= 5) else None
        b_ge_8_escaped = bool(escape_audit and escape_audit.get("b_ge_8_escaped"))
        total_false_refutes = sum(map(lambda r: int(r["false_refute"]), sat_rows))  # type: ignore[arg-type]
        total_sound_viols = sum(map(lambda r: int(r["sound_viols"]), sat_rows))  # type: ignore[arg-type]
        verdict = (
            "FALSIFIED_FALSE_REFUTE"
            if (total_false_refutes > 0 or total_sound_viols > 0)
            else ("BARRIER_SIMPLEX_MIRAGE_AND_EXP_WINDOW_COMPLEXITY" if (not finite_cliff_ok or b_ge_8_escaped) else "CANDIDATE_FINITE_CLIFF")
        )
        return {
            "domain": "sliding_window_int_hull", "candidate_id": "CAND-0326",
            "has_scipy": HAS_SCIPY, "max_b": cfg.max_b, "verdict": verdict,
            "finite_cliff_3x1": finite_cliff_ok, "false_refutes": total_false_refutes,
            "sound_viols": total_sound_viols, "n_unsat_cases": len(unsat_rows),
            "n_sat_controls": len(sat_rows),
            "unsat_3x1_k_crit": list(map(lambda r: {"B": r["bits_b"], "L": r["horizon_l"], "k_crit": r["k_crit"], "k_minus_b": r["k_crit_minus_b"], "k_over_l": r["k_crit_over_l"]}, pos_rows)),
            "k_equals_b_escape_audit": escape_audit,
            "unsat_cases": list(unsat_rows), "sat_controls": list(sat_rows),
            "collatz_conjecture_closed": False,
        }


class SlidingWindowIntHullAnalyzer(BaseRoundTriageAnalyzer):
    """Wall 1 facade for Overnight W02 sliding-window integer-hull horizon triage."""

    @property
    def domain_name(self) -> str:
        return "sliding_window_int_hull"

    def _default_config(self) -> SlidingWindowIntHullConfig:
        return SlidingWindowIntHullConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg = config if isinstance(config, SlidingWindowIntHullConfig) else SlidingWindowIntHullConfig()
        return SlidingWindowIntHullEngine(cfg).run()

# APAF Bioinformatics | sliding_window_int_hull.py | Approved | 2026-12-23
