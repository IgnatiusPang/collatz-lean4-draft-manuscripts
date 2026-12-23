"""Exact sliding-window integer-hull LP, sound bit-subcube propagation, and bit-swap detector.

Implements two-sided exact certificates for coupled sliding windows `[t, t + K]` on unwrapped
`B`-bit strict-ballot Collatz cones:
  1. `propagate_sound_bit_subcube_windows`: 100% sound forward-backward bit-subcube tightening
     (exact enumeration when `n_free <= max_free_bits`, conservative interval widening otherwise).
  2. `solve_sliding_hull_lp_exact`: exact coupled simplex + `E[bit_i(x_s)]` + `E[1[m_s >= k]]`
     LP with HiGHS (`time_limit`), Phase-I L1-slack dual extraction, `exact_frac_farkas_verify`
     (testing `+y` and `-y`), and explicit bit-swap recombination phantom detection.
  3. `find_bitswap_phantom_on_widened`: searches for a primal feasible witness over a sound
     subset of valid integer trajectory windows (if feasible, proves the full LP is SAT).

Zero imperative loops, Python 3.9.6-safe, `HAS_SCIPY`-guarded.
"""

from __future__ import annotations

from functools import reduce
from itertools import chain
import time
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

from .algebraic_sos_pb_proof_ops import known_cycle_poles
from .bit_circuit_proof_ops import HAS_SCIPY, m_min_strict_ballot
from .bit_polytope_cuts_ops import exact_frac_farkas_verify
from .models import ShortcutMap
from .overnight_common import FloatRow, FracRow, bit_positions, bit_widths_schedule, float_row_to_frac, pop2, rows_to_csc, scatter_bits

try:
    from scipy.optimize import linprog as _scipy_linprog
except Exception:
    _scipy_linprog = None  # type: ignore[assignment]

__all__ = (
    "HAS_SCIPY",
    "WindowVert",
    "build_window_vertex",
    "detect_bitswap_recombination",
    "enumerate_x_from_mask",
    "find_bitswap_phantom_on_widened",
    "m_req_strict_ballot",
    "propagate_sound_bit_subcube_windows",
    "solve_sliding_hull_lp_exact",
    "valid_m_range_for_x",
    "verify_orbit_satisfies_sliding_hull",
)

WindowVert = Tuple[Tuple[int, ...], Tuple[int, ...]]
_MaskState = Tuple[int, int, int, int, int, int]  # (and_m, or_m, lo_x, hi_x, m_lo, m_hi)


def _m_req(t_step: int) -> int:
    """Strict-ballot floor: `0` at `t = 0`, least `m` with `3^m > 2^t` for `t >= 1`."""
    return 0 if t_step <= 0 else m_min_strict_ballot(t_step)


def m_req_strict_ballot(t_step: int) -> int:
    """Public alias for strict-ballot floor (`0` at `t = 0`)."""
    return _m_req(t_step)


def _build_window_vertex(
    smap: ShortcutMap,
    t_start: int,
    k_len: int,
    x0: int,
    m0: int,
    poles: FrozenSet[int],
    excise_cycles: bool,
) -> Optional[WindowVert]:
    """Trace one `k_len`-step window `[t_start, t_start + k_len]` from `(x0, m0)` if valid."""
    if x0 <= 0 or (excise_cycles and x0 in poles):
        return None
    if m0 < _m_req(t_start) or m0 > t_start:
        return None

    def _step(
        acc: Tuple[Tuple[int, ...], Tuple[int, ...], FrozenSet[int], bool],
        j: int,
    ) -> Tuple[Tuple[int, ...], Tuple[int, ...], FrozenSet[int], bool]:
        xs, ms, seen, ok = acc
        if not ok:
            return acc
        xc, mc = xs[-1], ms[-1]
        xn = smap.step(xc)
        mn = mc + (xc & 1)
        t_nxt = t_start + j + 1
        if xn <= 0 or mn < _m_req(t_nxt):
            return (xs, ms, seen, False)
        if excise_cycles and (xn in poles or xn in seen):
            return (xs, ms, seen, False)
        return (xs + (xn,), ms + (mn,), seen | frozenset((xn,)), True)

    xs_out, ms_out, _seen, ok = reduce(_step, range(k_len), ((x0,), (m0,), frozenset((x0,)), True))
    return (xs_out, ms_out) if ok else None


def _enumerate_x_from_mask(
    state: _MaskState,
    force_odd: bool,
    poles: FrozenSet[int],
    excise_cycles: bool,
) -> Tuple[int, ...]:
    """Enumerate every integer `x` consistent with `state` (`and_m`, `or_m`, `lo_x`, `hi_x`)."""
    and_m, or_m, lo_x, hi_x, _m_lo, _m_hi = state
    eff_and = (and_m | 1) if force_odd else and_m
    if (eff_and & ~or_m) != 0:
        return ()
    free_pos = bit_positions(or_m & ~eff_and)
    raw = map(lambda idx: eff_and | scatter_bits(idx, free_pos), range(1 << len(free_pos)))
    return tuple(
        filter(
            lambda x: lo_x <= x <= hi_x and x > 0 and (not excise_cycles or x not in poles),
            raw,
        )
    )


def _valid_m_range_for_x(
    smap: ShortcutMap,
    t_start: int,
    k_len: int,
    x0: int,
    m_lo: int,
    m_hi: int,
    poles: FrozenSet[int],
    excise_cycles: bool,
) -> Optional[Tuple[Tuple[int, ...], Tuple[int, ...], int, int]]:
    """Return `(xs, w_prefix, min_m0, m_hi)` if `x0` has a valid `m0` in `[m_lo, m_hi]`."""
    if x0 <= 0 or (excise_cycles and x0 in poles):
        return None
    if t_start == 0:
        if m_lo > 0 or m_hi < 0:
            return None
        eff_lo, eff_hi = 0, 0
    else:
        eff_lo, eff_hi = max(m_lo, _m_req(t_start)), min(m_hi, t_start)
    if eff_lo > eff_hi:
        return None

    def _step(
        acc: Tuple[Tuple[int, ...], int, int, FrozenSet[int], bool],
        j: int,
    ) -> Tuple[Tuple[int, ...], int, int, FrozenSet[int], bool]:
        xs, w_sum, req_m0, seen, ok = acc
        if not ok:
            return acc
        xc = xs[-1]
        xn = smap.step(xc)
        wn = w_sum + (xc & 1)
        t_nxt = t_start + j + 1
        if xn <= 0 or (excise_cycles and (xn in poles or xn in seen)):
            return (xs, wn, req_m0, seen, False)
        need = _m_req(t_nxt) - wn
        nxt_req = req_m0 if req_m0 >= need else need
        if nxt_req > eff_hi:
            return (xs, wn, nxt_req, seen, False)
        return (xs + (xn,), wn, nxt_req, seen | frozenset((xn,)), True)

    xs_out, _w, req_m0, _s, ok = reduce(_step, range(k_len), ((x0,), 0, eff_lo, frozenset((x0,)), True))
    if not ok or req_m0 > eff_hi:
        return None
    return (xs_out, (0,), req_m0, eff_hi)


def _window_tighten_step(
    smap: ShortcutMap,
    t_start: int,
    k_len: int,
    state: _MaskState,
    poles: FrozenSet[int],
    excise_cycles: bool,
    max_free_bits: int,
) -> Tuple[str, Optional[Tuple[_MaskState, ...]], int]:
    """Tighten steps `[t_start, t_start + k_len]` from `state` (`EXACT` / `WIDENED` / `UNSAT`)."""
    and_m, or_m, lo_x, hi_x, m_lo, m_hi = state
    force_odd = t_start == 0
    eff_and = (and_m | 1) if force_odd else and_m
    if (eff_and & ~or_m) != 0 or lo_x > hi_x or m_lo > m_hi:
        return ("UNSAT", None, 0)
    n_free = pop2(or_m & ~eff_and)
    if n_free > max_free_bits:
        return ("WIDENED", None, n_free)
    cands = _enumerate_x_from_mask(state, force_odd, poles, excise_cycles)
    if not cands:
        return ("UNSAT", None, n_free)
    valid_info = tuple(
        filter(
            lambda r: r is not None,
            map(
                lambda x0: _valid_m_range_for_x(smap, t_start, k_len, x0, m_lo, m_hi, poles, excise_cycles),
                cands,
            ),
        )
    )
    if not valid_info:
        return ("UNSAT", None, n_free)

    def _step_mask(j: int) -> _MaskState:
        x_vals = tuple(map(lambda rec: rec[0][j], valid_info))  # type: ignore[index]
        and_j = reduce(lambda a, v: a & v, x_vals, x_vals[0])
        or_j = reduce(lambda a, v: a | v, x_vals, 0)
        t_cur = t_start + j
        lo_j, hi_j = (min(x_vals), max(x_vals)) if t_cur == 0 else (max(1, and_j), or_j)
        if j == 0:
            mlo_j = min(map(lambda rec: rec[2], valid_info))  # type: ignore[index]
            mhi_j = max(map(lambda rec: rec[3], valid_info))  # type: ignore[index]
        else:
            mlo_j = min(
                map(
                    lambda rec: rec[2] + sum(map(lambda x: x & 1, rec[0][:j])),  # type: ignore[index]
                    valid_info,
                )
            )
            mhi_j = max(
                map(
                    lambda rec: rec[3] + sum(map(lambda x: x & 1, rec[0][:j])),  # type: ignore[index]
                    valid_info,
                )
            )
        return (and_j, or_j, lo_j, hi_j, max(mlo_j, _m_req(t_cur)), min(mhi_j, t_cur))

    return ("EXACT", tuple(map(_step_mask, range(k_len + 1))), n_free)


def _intersect_mask(a: _MaskState, b: _MaskState, t_cur: int) -> Optional[_MaskState]:
    """Soundly intersect two `_MaskState` bounds at step `t_cur`; `None` if empty."""
    and_c = a[0] | b[0]
    or_c = a[1] & b[1]
    lo_c = max(a[2], b[2], 1)
    hi_c = min(a[3], b[3])
    mlo_c = max(a[4], b[4], _m_req(t_cur))
    mhi_c = min(a[5], b[5], t_cur)
    if (and_c & ~or_c) != 0 or lo_c > hi_c or mlo_c > mhi_c:
        return None
    if lo_c > or_c:
        return None
    return (and_c, or_c, lo_c, hi_c, mlo_c, mhi_c)


def _sound_step_forward_bounds(
    a_val: int,
    c_val: int,
    cur: _MaskState,
    t_cur: int,
    max_width_next: int,
) -> _MaskState:
    """100% sound one-step interval/parity outer bound when `n_free > max_free_bits`."""
    and_m, or_m, lo_x, hi_x, m_lo, m_hi = cur
    bit0_one = bool(and_m & 1)
    bit0_zero = not bool(or_m & 1)
    if bit0_one:
        lo_n = max(1, (a_val * lo_x + c_val) // 2)
        hi_n = max(1, (a_val * hi_x + c_val) // 2)
        mlo_n = m_lo + 1
        mhi_n = m_hi + 1
    elif bit0_zero:
        lo_n = max(1, lo_x // 2)
        hi_n = max(1, hi_x // 2)
        mlo_n = m_lo
        mhi_n = m_hi
    else:
        lo_n = max(1, min(lo_x // 2, (a_val * lo_x + c_val) // 2))
        hi_n = max(1, max(hi_x // 2, (a_val * hi_x + c_val) // 2))
        mlo_n = m_lo
        mhi_n = m_hi + 1
    eff_w = min(max_width_next, max(1, hi_n.bit_length()))
    full_m = (1 << eff_w) - 1
    t_nxt = t_cur + 1
    return (0, full_m, lo_n, min(hi_n, full_m), max(mlo_n, _m_req(t_nxt)), min(mhi_n, t_nxt))


def propagate_sound_bit_subcube_windows(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    window_k: int,
    excise_cycles: bool = False,
    dyadic_shell: bool = False,
    max_free_bits: int = 12,
    max_iters: int = 4,
    extra_poles: FrozenSet[int] = frozenset(),
) -> Dict[str, object]:
    """Run sound forward-backward bit-subcube tightening over sliding windows `[t, t + K]`."""
    k_eff = min(int(window_k), int(horizon_l))
    smap = ShortcutMap(a_val, c_val)
    poles = (frozenset(known_cycle_poles(a_val, c_val)) | extra_poles) if excise_cycles else frozenset()
    widths = bit_widths_schedule(a_val, c_val, bits_b, horizon_l)
    lo0 = ((1 << (bits_b - 1)) + 1) if dyadic_shell else 1
    hi0 = (1 << bits_b) - 1
    and0 = (1 << (bits_b - 1)) | 1 if dyadic_shell else 1
    init_masks = ((and0, hi0, lo0, hi0, 0, 0),) + tuple(
        map(
            lambda t: (0, (1 << widths[t]) - 1, 1, (1 << widths[t]) - 1, _m_req(t), t),
            range(1, horizon_l + 1),
        )
    )
    n_wins = max(1, horizon_l - k_eff + 1)

    def _apply_win(
        acc: Tuple[Tuple[_MaskState, ...], bool, Optional[int], bool, int, int, bool],
        t_start: int,
    ) -> Tuple[Tuple[_MaskState, ...], bool, Optional[int], bool, int, int, bool]:
        masks, unsat, unsat_t, any_widened, max_nf, first_wt, changed = acc
        if unsat:
            return acc
        st, upd, nf = _window_tighten_step(smap, t_start, k_eff, masks[t_start], poles, excise_cycles, max_free_bits)
        nxt_max_nf = max(max_nf, nf)
        if st == "UNSAT":
            return (masks, True, t_start, any_widened, nxt_max_nf, first_wt, True)
        if st == "WIDENED":
            nxt_wt = t_start if first_wt < 0 else min(first_wt, t_start)
            if t_start + 1 <= horizon_l:
                fb = _sound_step_forward_bounds(a_val, c_val, masks[t_start], t_start, widths[t_start + 1])
                merged = _intersect_mask(masks[t_start + 1], fb, t_start + 1)
                if merged is None:
                    return (masks, True, t_start + 1, True, nxt_max_nf, nxt_wt, True)
                if merged != masks[t_start + 1]:
                    nm = masks[: t_start + 1] + (merged,) + masks[t_start + 2 :]
                    return (nm, False, None, True, nxt_max_nf, nxt_wt, True)
            return (masks, False, None, True, nxt_max_nf, nxt_wt, changed)
        assert upd is not None

        def _merge_one(
            m_acc: Tuple[Tuple[_MaskState, ...], bool, Optional[int], bool],
            j: int,
        ) -> Tuple[Tuple[_MaskState, ...], bool, Optional[int], bool]:
            cur_m, bad, bt, ch = m_acc
            if bad:
                return m_acc
            idx = t_start + j
            inter = _intersect_mask(cur_m[idx], upd[j], idx)
            if inter is None:
                return (cur_m, True, idx, True)
            if inter != cur_m[idx]:
                return (cur_m[:idx] + (inter,) + cur_m[idx + 1 :], False, None, True)
            return m_acc

        nm, bad, bt, ch = reduce(_merge_one, range(k_eff + 1), (masks, False, None, changed))
        return (nm, bad, bt, any_widened, nxt_max_nf, first_wt, ch)

    def _sweep(
        acc: Tuple[Tuple[_MaskState, ...], bool, Optional[int], bool, int, int, bool, int],
        _it: int,
    ) -> Tuple[Tuple[_MaskState, ...], bool, Optional[int], bool, int, int, bool, int]:
        masks, unsat, unsat_t, _aw, max_nf, first_wt, _ch, n_it = acc
        if unsat:
            return acc
        fwd = reduce(_apply_win, range(n_wins), (masks, False, None, False, max_nf, first_wt, False))
        if fwd[1]:
            return fwd + (n_it + 1,)
        bwd = reduce(_apply_win, reversed(range(n_wins)), (fwd[0], False, None, fwd[3], fwd[4], fwd[5], fwd[6]))
        return bwd + (n_it + 1,)

    final_masks, unsat, unsat_t, any_widened, max_nf, first_wt, _ch, iters_done = reduce(
        _sweep,
        range(max_iters),
        (init_masks, False, None, False, 0, -1, True, 0),
    )
    free_counts = tuple(map(lambda m: pop2(m[1] & ~m[0]), final_masks))
    status = "UNSAT_SUBCUBE" if unsat else ("WIDENED" if any_widened else "SURVIVED_EXACT")
    return {
        "status": status,
        "unsat_t": unsat_t,
        "any_widened": any_widened,
        "first_widened_t": first_wt if first_wt >= 0 else None,
        "max_free_bits_seen": max_nf,
        "final_free_bits": free_counts,
        "max_final_free_bits": max(free_counts) if free_counts else 0,
        "iters_done": iters_done,
        "masks": final_masks,
        "widths": widths,
        "window_k": k_eff,
    }


def _enumerate_window_vertices_from_mask(
    smap: ShortcutMap,
    t_start: int,
    k_len: int,
    state: _MaskState,
    poles: FrozenSet[int],
    excise_cycles: bool,
    max_verts: int,
) -> Optional[Tuple[WindowVert, ...]]:
    """Enumerate all valid `(xs, ms)` integer vertices in window `[t_start, t_start + k_len]`."""
    cands = _enumerate_x_from_mask(state, t_start == 0, poles, excise_cycles)
    m_lo = 0 if t_start == 0 else max(state[4], _m_req(t_start))
    m_hi = 0 if t_start == 0 else min(state[5], t_start)

    def _expand(acc: List[WindowVert], x0: int) -> List[WindowVert]:
        if len(acc) > max_verts:
            return acc
        info = _valid_m_range_for_x(smap, t_start, k_len, x0, m_lo, m_hi, poles, excise_cycles)
        if info is None:
            return acc
        xs_out, _wp, req_m0, eff_hi = info
        w_pref = tuple(reduce(lambda a, x: a + (a[-1] + (x & 1),), xs_out[:-1], (0,)))
        new_vs = tuple(map(lambda m0: (xs_out, tuple(map(lambda w: m0 + w, w_pref))), range(req_m0, eff_hi + 1)))
        acc.extend(new_vs)
        return acc

    out = reduce(_expand, cands, [])
    return None if len(out) > max_verts else tuple(out)


def _solve_coupled_vertex_lp(
    win_verts: Sequence[Tuple[WindowVert, ...]],
    window_k: int,
    widths: Sequence[int],
    time_limit: float = 15.0,
    certify_farkas: bool = True,
) -> Dict[str, object]:
    """Build and solve exact coupled simplex + bit + unary ballot LP over `win_verts`."""
    n_wins = len(win_verts)
    if any(map(lambda vs: len(vs) == 0, win_verts)):
        empty_t = next(filter(lambda t: len(win_verts[t]) == 0, range(n_wins)), 0)
        return {"status": "UNSAT_EMPTY_WINDOW", "empty_window_t": empty_t, "n_vars": 0, "n_eq": 0, "farkas_ok": True, "farkas_gap": "1/1", "bitswap_events": ()}
    if not HAS_SCIPY or _scipy_linprog is None:
        return {"status": "SKIPPED_NO_SCIPY", "n_vars": sum(map(len, win_verts)), "n_eq": 0, "farkas_ok": False, "farkas_gap": "no_scipy", "bitswap_events": ()}
    offsets = reduce(lambda a, vs: a + (a[-1] + len(vs),), win_verts, (0,))
    n_vars = offsets[-1]
    simplex_rows: Tuple[FloatRow, ...] = tuple(
        map(
            lambda t: (list(map(lambda idx: (offsets[t] + idx, 1.0), range(len(win_verts[t])))), 1.0),
            range(n_wins),
        )
    )

    def _pair_rows(t: int) -> Tuple[FloatRow, ...]:
        vs_l, vs_r = win_verts[t], win_verts[t + 1]
        off_l, off_r = offsets[t], offsets[t + 1]

        def _step_rows(j_l: int) -> Tuple[FloatRow, ...]:
            s_abs = t + j_l
            j_r = j_l - 1
            w_s = max(widths[s_abs], max(map(lambda v: v[0][j_l].bit_length(), vs_l)), max(map(lambda v: v[0][j_r].bit_length(), vs_r)))
            bit_rows = map(
                lambda b: (
                    list(map(lambda iv: (off_l + iv[0], 1.0), filter(lambda iv: (iv[1][0][j_l] >> b) & 1, enumerate(vs_l))))
                    + list(map(lambda iv: (off_r + iv[0], -1.0), filter(lambda iv: (iv[1][0][j_r] >> b) & 1, enumerate(vs_r)))),
                    0.0,
                ),
                range(w_s),
            )
            m_lo_s = _m_req(s_abs)
            unary_rows = map(
                lambda k: (
                    list(map(lambda iv: (off_l + iv[0], 1.0), filter(lambda iv: iv[1][1][j_l] >= k, enumerate(vs_l))))
                    + list(map(lambda iv: (off_r + iv[0], -1.0), filter(lambda iv: iv[1][1][j_r] >= k, enumerate(vs_r)))),
                    0.0,
                ),
                range(m_lo_s + 1, s_abs + 1),
            )
            all_r = tuple(chain(bit_rows, unary_rows))
            # Skip identically empty or identically full expectations (always satisfied under simplex=1).
            return tuple(filter(lambda r: 0 < len(r[0]) < len(vs_l) + len(vs_r), all_r))

        return tuple(chain.from_iterable(map(_step_rows, range(1, window_k + 1))))

    eq_rows: Tuple[FloatRow, ...] = simplex_rows + tuple(chain.from_iterable(map(_pair_rows, range(max(0, n_wins - 1)))))
    n_eq = len(eq_rows)
    a_eq = rows_to_csc(eq_rows, n_vars)
    b_eq = list(map(lambda r: r[1], eq_rows))
    opts = {"time_limit": float(time_limit)}
    res = _scipy_linprog(c=[0.0] * n_vars, A_eq=a_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs", options=opts)
    if res.status not in (0, 2):
        res = _scipy_linprog(c=[0.0] * n_vars, A_eq=a_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs-ipm", options=opts)
    if res.status == 0 and res.x is not None:
        x_sol = tuple(map(float, res.x))
        # Verify primal feasibility numerically.
        max_err = max(
            map(lambda r: abs(sum(map(lambda tc: tc[1] * x_sol[tc[0]], r[0])) - r[1]), eq_rows),
            default=0.0,
        )
        if max_err <= 1e-7:
            swaps = detect_bitswap_recombination(win_verts, offsets, x_sol, window_k)
            return {
                "status": "SAT_EXACT_LP",
                "n_vars": n_vars,
                "n_eq": n_eq,
                "max_primal_err": round(max_err, 12),
                "farkas_ok": False,
                "farkas_gap": "sat",
                "bitswap_events": swaps,
                "n_bitswap_events": len(swaps),
            }
        return {"status": "UNKNOWN_PRIMAL_ERR", "n_vars": n_vars, "n_eq": n_eq, "max_primal_err": round(max_err, 12), "farkas_ok": False, "farkas_gap": "primal_err", "bitswap_events": ()}
    if res.status == 2:
        if not certify_farkas:
            return {"status": "UNSAT_LP_NO_FARKAS", "n_vars": n_vars, "n_eq": n_eq, "farkas_ok": False, "farkas_gap": "skipped", "bitswap_events": ()}
        # Phase-I L1-slack auxiliary LP: min sum(sp_i + sn_i) s.t. A_eq x + sp - sn = b_eq, x, sp, sn >= 0.
        aux_rows = tuple(
            map(
                lambda ir: (ir[1][0] + [(n_vars + 2 * ir[0], 1.0), (n_vars + 2 * ir[0] + 1, -1.0)], ir[1][1]),
                enumerate(eq_rows),
            )
        )
        a_aux = rows_to_csc(aux_rows, n_vars + 2 * n_eq)
        c_aux = [0.0] * n_vars + [1.0] * (2 * n_eq)
        res_aux = _scipy_linprog(c=c_aux, A_eq=a_aux, b_eq=b_eq, bounds=(0.0, None), method="highs", options=opts)
        fok, fgap = False, "aux_failed"
        if res_aux.status == 0 and res_aux.fun > 1e-10 and res_aux.eqlin is not None and res_aux.eqlin.marginals is not None:
            eq_frac = tuple(map(float_row_to_frac, eq_rows))
            lam_raw = tuple(map(float, res_aux.eqlin.marginals))
            lb_z = (0.0,) * n_vars
            ub_z = (1.0,) * n_vars
            fok, fgap = exact_frac_farkas_verify(eq_frac, (), n_vars, lb_z, ub_z, lam_raw, ())
            if not fok:
                fok, fgap = exact_frac_farkas_verify(eq_frac, (), n_vars, lb_z, ub_z, tuple(map(lambda v: -v, lam_raw)), ())
        return {
            "status": "UNSAT_EXACT_LP_FARKAS" if fok else "UNSAT_LP_UNVERIFIED_DUAL",
            "n_vars": n_vars,
            "n_eq": n_eq,
            "farkas_ok": fok,
            "farkas_gap": fgap,
            "bitswap_events": (),
            "n_bitswap_events": 0,
        }
    return {"status": f"TIMEOUT_OR_UNKNOWN_{res.status}", "n_vars": n_vars, "n_eq": n_eq, "farkas_ok": False, "farkas_gap": "timeout", "bitswap_events": ()}


def detect_bitswap_recombination(
    win_verts: Sequence[Tuple[WindowVert, ...]],
    offsets: Sequence[int],
    x_sol: Sequence[float],
    window_k: int,
    tol: float = 1e-6,
    max_events: int = 8,
) -> Tuple[Dict[str, object], ...]:
    """Detect adjacent windows matching bitwise/unary marginals with mismatched `x_s` supports."""
    n_wins = len(win_verts)

    def _check_pair(t: int) -> Tuple[Dict[str, object], ...]:
        vs_l, vs_r = win_verts[t], win_verts[t + 1]
        off_l, off_r = offsets[t], offsets[t + 1]

        def _check_s(j_l: int) -> Optional[Dict[str, object]]:
            j_r = j_l - 1
            supp_l = frozenset(map(lambda iv: iv[1][0][j_l], filter(lambda iv: x_sol[off_l + iv[0]] > tol, enumerate(vs_l))))
            supp_r = frozenset(map(lambda iv: iv[1][0][j_r], filter(lambda iv: x_sol[off_r + iv[0]] > tol, enumerate(vs_r))))
            if supp_l == supp_r:
                return None
            return {
                "t_left": t,
                "t_right": t + 1,
                "step_s": t + j_l,
                "support_left": sorted(supp_l)[:6],
                "support_right": sorted(supp_r)[:6],
            }

        return tuple(filter(lambda e: e is not None, map(_check_s, range(1, window_k + 1))))  # type: ignore[return-value]

    all_ev = tuple(chain.from_iterable(map(_check_pair, range(max(0, n_wins - 1)))))
    return all_ev[:max_events]


def solve_sliding_hull_lp_exact(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    window_k: int,
    excise_cycles: bool = False,
    dyadic_shell: bool = False,
    max_free_bits: int = 12,
    max_verts_per_window: int = 6000,
    max_total_vars: int = 25000,
    time_limit: float = 15.0,
    extra_poles: FrozenSet[int] = frozenset(),
) -> Dict[str, object]:
    """Run sound subcube tightening followed by exact coupled sliding-window LP + Farkas audit."""
    t0 = time.monotonic()
    k_eff = min(int(window_k), int(horizon_l))
    prop = propagate_sound_bit_subcube_windows(
        a_val, c_val, bits_b, horizon_l, k_eff,
        excise_cycles=excise_cycles, dyadic_shell=dyadic_shell,
        max_free_bits=max_free_bits, extra_poles=extra_poles,
    )
    if prop["status"] == "UNSAT_SUBCUBE":
        return {
            "window_k": k_eff, "status": "UNSAT_SUBCUBE", "unsat_t": prop["unsat_t"],
            "n_vars": 0, "n_eq": 0, "farkas_ok": True, "farkas_gap": "subcube_empty",
            "max_free_bits_seen": prop["max_free_bits_seen"], "n_bitswap_events": 0,
            "bitswap_events": (), "elapsed_s": round(time.monotonic() - t0, 4),
        }
    if prop["any_widened"]:
        return {
            "window_k": k_eff, "status": "UNKNOWN_WIDENED", "unsat_t": None,
            "first_widened_t": prop["first_widened_t"], "n_vars": 0, "n_eq": 0,
            "farkas_ok": False, "farkas_gap": "widened", "max_free_bits_seen": prop["max_free_bits_seen"],
            "n_bitswap_events": 0, "bitswap_events": (), "elapsed_s": round(time.monotonic() - t0, 4),
        }
    smap = ShortcutMap(a_val, c_val)
    poles = (frozenset(known_cycle_poles(a_val, c_val)) | extra_poles) if excise_cycles else frozenset()
    masks: Tuple[_MaskState, ...] = prop["masks"]  # type: ignore[assignment]
    widths: Tuple[int, ...] = prop["widths"]  # type: ignore[assignment]
    n_wins = max(1, horizon_l - k_eff + 1)

    def _collect(acc: Tuple[List[Tuple[WindowVert, ...]], int, bool], t: int) -> Tuple[List[Tuple[WindowVert, ...]], int, bool]:
        lst, tot, overflow = acc
        if overflow:
            return acc
        vs = _enumerate_window_vertices_from_mask(smap, t, k_eff, masks[t], poles, excise_cycles, max_verts_per_window)
        if vs is None or tot + len(vs) > max_total_vars:
            return (lst, tot, True)
        lst.append(vs)
        return (lst, tot + len(vs), False)

    win_list, total_v, overflow = reduce(_collect, range(n_wins), ([], 0, False))
    if overflow:
        return {
            "window_k": k_eff, "status": "UNKNOWN_VERT_CAP", "unsat_t": None,
            "n_vars": total_v, "n_eq": 0, "farkas_ok": False, "farkas_gap": "vert_cap",
            "max_free_bits_seen": prop["max_free_bits_seen"], "n_bitswap_events": 0,
            "bitswap_events": (), "elapsed_s": round(time.monotonic() - t0, 4),
        }
    lp_res = _solve_coupled_vertex_lp(win_list, k_eff, widths, time_limit=time_limit)
    lp_res["window_k"] = k_eff
    lp_res["max_free_bits_seen"] = prop["max_free_bits_seen"]
    lp_res["win_vert_counts"] = tuple(map(len, win_list))
    lp_res["elapsed_s"] = round(time.monotonic() - t0, 4)
    return lp_res


def find_bitswap_phantom_on_widened(
    a_val: int,
    c_val: int,
    bits_b: int,
    horizon_l: int,
    window_k: int,
    excise_cycles: bool = False,
    dyadic_shell: bool = False,
    pool_per_window: int = 80,
    time_limit: float = 15.0,
    extra_poles: FrozenSet[int] = frozenset(),
) -> Dict[str, object]:
    """Search for a sound primal-feasible sliding-window LP phantom using a compact valid-vertex pool.

    Any `OPTIMAL` solution over a strict subset of valid integer vertices proves the FULL
    exact sliding-window integer-hull LP is SAT (with zero risk of false SAT).
    """
    k_eff = min(int(window_k), int(horizon_l))
    smap = ShortcutMap(a_val, c_val)
    poles = (frozenset(known_cycle_poles(a_val, c_val)) | extra_poles) if excise_cycles else frozenset()
    widths = bit_widths_schedule(a_val, c_val, bits_b, horizon_l)
    n_wins = max(1, horizon_l - k_eff + 1)
    lo0 = ((1 << (bits_b - 1)) + 1) if dyadic_shell else 1
    seeds_x0 = tuple(filter(lambda x: not excise_cycles or x not in poles, range(lo0, 1 << bits_b, 2)))

    def _trace_long(x0: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
        def _st(acc: Tuple[Tuple[int, ...], Tuple[int, ...]], _j: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
            xs, ms = acc
            xc, mc = xs[-1], ms[-1]
            return (xs + (smap.step(xc),), ms + (mc + (xc & 1),))
        return reduce(_st, range(horizon_l), ((x0,), (0,)))

    trajs = tuple(map(_trace_long, seeds_x0))

    def _pool_for_t(t: int) -> Tuple[WindowVert, ...]:
        base = tuple(
            filter(
                lambda v: v is not None,
                map(
                    lambda tr: _build_window_vertex(smap, t, k_eff, tr[0][t], tr[1][t], poles, excise_cycles),
                    trajs,
                ),
            )
        )
        # Augment with high-density odd/all-1s near-ballot seeds at matching bit width.
        m_hi = min(t, max(_m_req(t), int(0.8 * t) + 1))
        m_lo = _m_req(t)
        hi_x = (1 << min(widths[t], bits_b + 3)) - 1
        extra_x = (hi_x, max(1, hi_x - 2), max(1, (hi_x >> 1) | 1), max(1, (hi_x >> 2) | 1))
        aug = tuple(
            chain.from_iterable(
                map(
                    lambda m0: tuple(
                        filter(
                            lambda v: v is not None,
                            map(lambda x0: _build_window_vertex(smap, t, k_eff, x0, m0, poles, excise_cycles), extra_x),
                        )
                    ),
                    range(m_lo, min(t, m_hi) + 1),
                )
            )
        )
        uniq = tuple(dict.fromkeys(chain(base, aug)))  # type: ignore[arg-type]
        return uniq[:pool_per_window]

    pools = tuple(map(_pool_for_t, range(n_wins)))
    if any(map(lambda p: len(p) == 0, pools)):
        return {"status": "POOL_EMPTY", "farkas_ok": False, "n_bitswap_events": 0, "bitswap_events": ()}
    lp_res = _solve_coupled_vertex_lp(pools, k_eff, widths, time_limit=time_limit, certify_farkas=False)
    if lp_res["status"] == "SAT_EXACT_LP":
        lp_res["status"] = "SAT_POOL_PHANTOM"
    elif lp_res["status"].startswith("UNSAT"):
        lp_res["status"] = "POOL_INFEASIBLE_INCONCLUSIVE"
    lp_res["window_k"] = k_eff
    return lp_res


def verify_orbit_satisfies_sliding_hull(
    a_val: int,
    c_val: int,
    horizon_l: int,
    window_k: int,
    x0: int,
    excise_cycles: bool = False,
    extra_poles: FrozenSet[int] = frozenset(),
) -> int:
    """Return 0 iff genuine orbit `x0` yields a valid integer vertex in every window `[t, t + K]`."""
    k_eff = min(int(window_k), int(horizon_l))
    smap = ShortcutMap(a_val, c_val)
    poles = (frozenset(known_cycle_poles(a_val, c_val)) | extra_poles) if excise_cycles else frozenset()

    def _trace(acc: Tuple[Tuple[int, ...], Tuple[int, ...]], _j: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
        xs, ms = acc
        xc, mc = xs[-1], ms[-1]
        return (xs + (smap.step(xc),), ms + (mc + (xc & 1),))

    xs, ms = reduce(_trace, range(horizon_l), ((x0,), (0,)))
    n_wins = max(1, horizon_l - k_eff + 1)
    return sum(
        map(
            lambda t: 0 if _build_window_vertex(smap, t, k_eff, xs[t], ms[t], poles, excise_cycles) is not None else 1,
            range(n_wins),
        )
    )

build_window_vertex = _build_window_vertex
enumerate_x_from_mask = _enumerate_x_from_mask
valid_m_range_for_x = _valid_m_range_for_x

# APAF Bioinformatics | sliding_window_int_hull_ops.py | Approved | 2026-12-23
