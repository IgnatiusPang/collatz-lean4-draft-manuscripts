"""Reusable Wall 1 Wu-horizon positive-c extinction, run-pair Baker, and Subspace/CZ height primitives."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, chain, combinations, groupby, takewhile
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .cascade_bhargava_supercrit_ops import exact_ballot_address_tree
from .foil_gate import (
    FoilCase,
    build_mod3_augmented_26_foil_gate,
    build_wu_horizon_foil_gate,
)
from .grid2d import LOG2_3, v2
from .models import Orbit, ShortcutMap
from .probes import fast_prime_factors, lll_reduce
from .quotient_chain import extract_odd_quotient_chain, verify_odd_quotient_recurrence


def _ballot_depth_and_trace(
    x0: int,
    a_val: int,
    c_val: int,
    l_cap: int,
    pow_2: Tuple[int, ...],
    pow_a: Tuple[int, ...],
) -> int:
    """Compute strict-ballot depth up to `l_cap` lazily via `takewhile + accumulate`."""

    def _step(state: Tuple[int, int, int, bool], t_idx: int) -> Tuple[int, int, int, bool]:
        x_cur, m_cur, _, _ = state
        odd = x_cur & 1
        m_nxt = m_cur + odd
        x_nxt = ((a_val * x_cur + c_val) >> 1) if odd else (x_cur >> 1)
        alive = pow_a[m_nxt] > pow_2[t_idx + 1]
        return (x_nxt, m_nxt, t_idx + 1, alive)

    stream = accumulate(range(l_cap), _step, initial=(x0, 0, 0, True))
    return sum(map(lambda _s: 1, takewhile(lambda st: st[3], stream))) - 1


def _detect_cycle_info(
    x0: int,
    a_val: int,
    c_val: int,
    max_horizon: int,
) -> Optional[Tuple[int, int, int, float]]:
    """Detect `(t_0, S, m_cyc, surplus_peak)` for an eventually-periodic orbit up to `max_horizon`."""
    sm = ShortcutMap(a_val, c_val)
    states = sm.iterate(x0, max_horizon)
    log2_a = math.log2(float(a_val))

    def _find(
        acc: Tuple[Dict[int, int], Optional[Tuple[int, int]]],
        item: Tuple[int, int],
    ) -> Tuple[Dict[int, int], Optional[Tuple[int, int]]]:
        seen, found = acc
        if found is not None:
            return acc
        t_idx, x_val = item
        if x_val in seen:
            return (seen, (seen[x_val], t_idx - seen[x_val]))
        nxt_seen = dict(seen)
        nxt_seen[x_val] = t_idx
        return (nxt_seen, None)

    _, found = reduce(_find, enumerate(states), ({}, None))
    if found is None:
        return None
    t0, period_s = found
    m_prefix = tuple(accumulate(states, lambda m_acc, x_v: m_acc + (x_v & 1), initial=0))
    m_cyc = m_prefix[t0 + period_s] - m_prefix[t0]
    surplus_peak = max(
        map(lambda t_i: m_prefix[t_i] * log2_a - float(t_i), range(t0, t0 + period_s + 1))
    )
    return (t0, period_s, m_cyc, surplus_peak)


def _audit_mod3_26_case_exit(
    case: FoilCase,
    max_foil_horizon: int,
    pow_2: Tuple[int, ...],
    pow_3: Tuple[int, ...],
    pow_5: Tuple[int, ...],
) -> Tuple[Dict[str, object], int, int]:
    """Measure exact exit depth and verify universal positive-c cycle-exit bound on one FoilCase."""
    a_val = case.map.a
    c_val = case.map.c
    pow_a = pow_5 if a_val == 5 else pow_3
    exit_d = _ballot_depth_and_trace(case.x0, a_val, c_val, max_foil_horizon, pow_2, pow_a)
    cyc_info = _detect_cycle_info(case.x0, a_val, c_val, max_foil_horizon)
    subcrit_bad = 0
    bound_bad = 0
    t0_v: Optional[int] = None
    period_s: Optional[int] = None
    m_cyc: Optional[int] = None
    upper_bd: Optional[int] = None
    if cyc_info is not None:
        t0_v, period_s, m_cyc, s_peak = cyc_info
        if a_val == 3 and c_val > 0:
            if not ((1 << period_s) > (3 ** m_cyc)):
                subcrit_bad = 1
            else:
                deficit = float(period_s) - float(m_cyc) * LOG2_3
                turns = max(0, int(math.floor(s_peak / deficit))) + 1
                upper_bd = t0_v + period_s * turns
                if exit_d > upper_bd:
                    bound_bad = 1
    row: Dict[str, object] = {
        "name": case.name,
        "family": case.foil_family,
        "map": case.map.label,
        "x0": case.x0,
        "c": c_val,
        "exit_depth": exit_d,
        "exited": exit_d < max_foil_horizon,
        "t0": t0_v,
        "period_s": period_s,
        "m_cyc": m_cyc,
        "upper_bound": upper_bd,
    }
    return (row, subcrit_bad, bound_bad)


def _scan_wu_record_ladder(
    a_val: int,
    c_val: int,
    max_x: int,
    l_cap: int,
    targets: Tuple[int, ...],
    pow_2: Tuple[int, ...],
    pow_a: Tuple[int, ...],
    label: str,
) -> Tuple[Dict[str, object], int]:
    """Scan odd seeds lazily up to `max_x` for strict-ballot champions and `mu_c(L)` floors."""

    def _upd(
        acc: Tuple[int, Tuple[Tuple[int, int], ...], Dict[int, Optional[int]]],
        x0: int,
    ) -> Tuple[int, Tuple[Tuple[int, int], ...], Dict[int, Optional[int]]]:
        best_bd, champs, floors = acc
        bd = _ballot_depth_and_trace(x0, a_val, c_val, l_cap, pow_2, pow_a)
        if bd <= best_bd:
            return acc
        new_champs = champs + ((x0, bd),)
        new_floors = {
            lv: (x0 if (floors[lv] is None and bd >= lv) else floors[lv])
            for lv in targets
        }
        return (bd, new_champs, new_floors)

    init_floors: Dict[int, Optional[int]] = {lv: None for lv in targets}
    best_bd, champions, floors = reduce(_upd, range(1, max_x, 2), (-1, (), init_floors))
    inf_val = max_x + 1

    def _mono_bad(idx: int) -> int:
        f_lo = floors[targets[idx]]
        f_hi = floors[targets[idx + 1]]
        v_lo = f_lo if f_lo is not None else inf_val
        v_hi = f_hi if f_hi is not None else inf_val
        return 1 if v_hi < v_lo else 0

    mono_viols = sum(map(_mono_bad, range(len(targets) - 1)))
    floor_rows = tuple(
        {
            "l_val": lv,
            "mu_c": floors[lv],
            "rate": round(math.log2(floors[lv]) / float(lv), 5) if (floors[lv] is not None and floors[lv] > 0) else None,
            "wu_poly_rate": round(10.0 * math.log2(float(lv)) / float(lv), 5),
            "cramer_rate": 0.05004,
        }
        for lv in targets
    )
    return (
        {
            "system": label,
            "a": a_val,
            "c": c_val,
            "max_x": max_x,
            "best_bd": best_bd,
            "champions": champions,
            "floors": floors,
            "floor_rows": floor_rows,
        },
        mono_viols,
    )


def _exact_dictionary_level(
    l_val: int,
    pow_2: Tuple[int, ...],
    pow_3: Tuple[int, ...],
) -> Tuple[Dict[str, object], int]:
    """Certify `mu_{+c}(L) == min((c*z) % 2^L for z in Z_L)` and `0^+` vs `0^-` gaps."""
    tree = exact_ballot_address_tree(l_val, 3, 1)
    z_vals = tuple(map(lambda node: node[0], tree))
    mod_l = 1 << l_val
    mask_l = mod_l - 1
    c_list = (1, 5, 7, 13, -1)

    def _check_c(c_val: int) -> Tuple[int, int, int]:
        mu_pred = min(map(lambda z_v: (c_val * z_v) & mask_l, z_vals))
        d_mu = _ballot_depth_and_trace(mu_pred, 3, c_val, l_val, pow_2, pow_3)
        bad = 0 if d_mu >= l_val else 1
        if bad == 0 and mu_pred > 1 and mu_pred <= 1024:
            smaller_bad = sum(
                map(
                    lambda x_v: 1 if _ballot_depth_and_trace(x_v, 3, c_val, l_val, pow_2, pow_3) >= l_val else 0,
                    range(1, mu_pred, 2),
                )
            )
            bad += smaller_bad
        return (c_val, mu_pred, bad)

    c_rows = tuple(map(_check_c, c_list))
    dict_bad = sum(map(lambda r: r[2], c_rows))
    pos_gaps = tuple(sorted(z_vals)[:8])
    neg_gaps = tuple(sorted(map(lambda z_v: mod_l - z_v, z_vals))[:8])
    return (
        {
            "l_val": l_val,
            "n_words": len(z_vals),
            "mu_by_c": {r[0]: r[1] for r in c_rows},
            "pos_gaps_8": pos_gaps,
            "neg_gaps_8": neg_gaps,
            "gap_asym_ratio": round(pos_gaps[0] / float(max(1, neg_gaps[0])), 4) if pos_gaps and neg_gaps else 0.0,
        },
        dict_bad,
    )


def positive_c_extinction_and_record_atlas_profile(
    max_foil_horizon: int = 2000,
    max_exact_l: int = 20,
    max_record_bits: int = 17,
    cmp_record_bits: int = 15,
    record_l_cap: int = 600,
) -> Dict[str, object]:
    """Audit Foil 1c positive-c extinction, Wu-horizon record ladder, 3x+c dict, and Foil 1d."""
    eff_foil_h = max(600, max_foil_horizon)
    eff_l_cap = max(200, record_l_cap)
    max_p_len = max(eff_foil_h, eff_l_cap, max_exact_l) + 4
    pow_2 = tuple(1 << t for t in range(max_p_len))
    pow_3 = tuple(3 ** m for m in range(max_p_len))
    pow_5 = tuple(5 ** m for m in range(max_p_len))

    gate26 = build_mod3_augmented_26_foil_gate()
    exit_res = tuple(
        map(lambda c_obj: _audit_mod3_26_case_exit(c_obj, eff_foil_h, pow_2, pow_3, pow_5), gate26.cases)
    )
    exit_rows = tuple(map(lambda r: r[0], exit_res))
    pos_cycle_subcrit_viols = sum(map(lambda r: r[1], exit_res))
    pos_cycle_bound_viols = sum(map(lambda r: r[2], exit_res))
    pos_c_rows = tuple(filter(lambda r: r["c"] > 0 and str(r["map"]).startswith("3x+"), exit_rows))
    pos_c_unextinguished = sum(map(lambda r: 0 if bool(r["exited"]) else 1, pos_c_rows))
    max_pos_c_exit = max(map(lambda r: int(r["exit_depth"]), pos_c_rows)) if pos_c_rows else 0
    all_pos_c_lt_600 = all(int(r["exit_depth"]) < 600 for r in pos_c_rows)

    targets = tuple(filter(lambda lv: lv <= eff_l_cap, (20, 40, 60, 80, 100, 120, 150, 200, 250, 300, 400, 500)))
    max_x_p1 = 1 << max(8, max_record_bits)
    max_x_cmp = 1 << max(8, min(max_record_bits, cmp_record_bits))

    p1_lad, p1_mono = _scan_wu_record_ladder(3, 1, max_x_p1, eff_l_cap, targets, pow_2, pow_3, "3x+1")
    cmp_specs = (
        ("3x+5", 3, 5, pow_3),
        ("3x+7", 3, 7, pow_3),
        ("3x+13", 3, 13, pow_3),
        ("3x-1", 3, -1, pow_3),
        ("3x-5", 3, -5, pow_3),
        ("5x+1", 5, 1, pow_5),
    )
    cmp_res = tuple(
        map(lambda s: _scan_wu_record_ladder(s[1], s[2], max_x_cmp, eff_l_cap, targets, pow_2, s[3], s[0]), cmp_specs)
    )
    cmp_ladders = tuple(map(lambda r: r[0], cmp_res))
    record_mono_viols = p1_mono + sum(map(lambda r: r[1], cmp_res))

    eff_ex_l = max(8, min(21, max_exact_l))
    ex_levels = tuple(sorted(set(filter(lambda v: v <= eff_ex_l, (8, 12, 16, eff_ex_l)))))
    dict_res = tuple(map(lambda lv: _exact_dictionary_level(lv, pow_2, pow_3), ex_levels))
    dict_rows = tuple(map(lambda r: r[0], dict_res))
    dict_mu_viols = sum(map(lambda r: r[1], dict_res))

    wu_gate = build_wu_horizon_foil_gate(horizon=eff_l_cap)
    foil1d_cases = tuple(filter(lambda cs: cs.foil_family == "Foil1d_LargePosC", wu_gate.cases))

    def _chk_foil1d(cs: FoilCase) -> int:
        orb = cs.build_orbit()
        ok = (
            cs.x0 == 1
            and cs.map.c > 0
            and math.gcd(cs.x0, cs.map.c) == 1
            and orb.ballot_depth >= cs.horizon
        )
        return 0 if ok else 1

    foil1d_viols = sum(map(_chk_foil1d, foil1d_cases))
    return {
        "pos_cycle_subcrit_viols": pos_cycle_subcrit_viols,
        "pos_cycle_bound_viols": pos_cycle_bound_viols,
        "record_mono_viols": record_mono_viols,
        "dict_mu_viols": dict_mu_viols,
        "foil1d_viols": foil1d_viols,
        "pos_c_unextinguished": pos_c_unextinguished,
        "max_pos_c_exit_depth": max_pos_c_exit,
        "all_pos_c_lt_600": all_pos_c_lt_600,
        "exit_rows": exit_rows,
        "pos_c_rows": pos_c_rows,
        "p1_ladder": p1_lad,
        "cmp_ladders": cmp_ladders,
        "dict_rows": dict_rows,
        "foil1d_count": len(foil1d_cases),
        "wu_gate_count": len(wu_gate.cases),
        "targets": targets,
    }


def _zero_runs_from_bits(bits_int: int, length: int) -> Tuple[Tuple[int, int], ...]:
    """Extract maximal contiguous 0-runs `(a_j, b_j)` from LSB-first parity word bits."""
    bit_seq = tuple((bits_int >> idx) & 1 for idx in range(length))

    def _step(
        acc: Tuple[int, Tuple[Tuple[int, int], ...]],
        entry: Tuple[int, object],
    ) -> Tuple[int, Tuple[Tuple[int, int], ...]]:
        pos, runs = acc
        b_val, grp = entry
        span = sum(1 for _ in grp)
        nxt_runs = runs + ((pos, pos + span),) if b_val == 0 else runs
        return (pos + span, nxt_runs)

    _, zruns = reduce(_step, groupby(bit_seq), (0, ()))
    return zruns


def _collect_champion_specs(
    p1_ladder: Dict[str, object],
    cmp_ladders: Tuple[Dict[str, object], ...],
    ctrl_horizon: int = 120,
) -> Tuple[Tuple[str, int, int, int, int], ...]:
    """Build deduplicated `(label, a, c, x0, horizon)` champion + control orbit list."""

    def _from_ladder(
        lad: Dict[str, object],
        keep_last: int,
        min_x: int = 3,
        min_l: int = 20,
    ) -> Tuple[Tuple[str, int, int, int, int], ...]:
        a_v = int(lad["a"])
        c_v = int(lad["c"])
        lbl = str(lad["system"])
        champs = tuple(filter(lambda p: p[0] >= min_x and p[1] >= min_l, lad["champions"]))
        sel = champs[-keep_last:]
        return tuple(map(lambda p: (f"{lbl}@{p[0]}", a_v, c_v, int(p[0]), int(p[1])), sel))

    p1_specs = _from_ladder(p1_ladder, keep_last=5, min_x=27, min_l=50)
    p5_lad = next(filter(lambda l_d: l_d["system"] == "3x+5", cmp_ladders))
    p13_lad = next(filter(lambda l_d: l_d["system"] == "3x+13", cmp_ladders))
    p5_specs = _from_ladder(p5_lad, keep_last=2, min_x=19, min_l=40)
    p13_specs = _from_ladder(p13_lad, keep_last=2, min_x=19, min_l=40)

    wu_ctrl = build_wu_horizon_foil_gate(horizon=ctrl_horizon)
    f1d_bal = next(filter(lambda cs: "balanced" in cs.name, wu_ctrl.cases))
    mod_f3 = 1 << 84
    z_f3 = (-65 * pow(49, -1, mod_f3)) % mod_f3
    controls = (
        ("3x-1@5", 3, -1, 5, ctrl_horizon),
        ("3x-1@17", 3, -1, 17, ctrl_horizon),
        ("5x+1@7", 5, 1, 7, ctrl_horizon),
        ("Foil1d_bal@1", 3, f1d_bal.map.c, 1, ctrl_horizon),
        ("Foil3_p49@B4", 3, 1, z_f3, 84),
    )
    return p1_specs + p5_specs + p13_specs + controls


def _analyse_run_pair_baker_orbit(
    spec: Tuple[str, int, int, int, int],
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Verify #583 recurrence, S-unit identity, drift, v_2 jumps, and Baker proxy on one orbit."""
    label, a_val, c_val, x0, horizon = spec
    orb = ShortcutMap(a_val, c_val).orbit(x0, horizon)
    word = orb.word
    states = orb.states
    m_pref = tuple(accumulate(states, lambda acc, xv: acc + (xv & 1), initial=0))
    m_tot = m_pref[horizon]
    y_l = states[horizon]

    # Exact global (2k+2)-term S-unit identity via maximal 0-runs (valid for all odd a >= 3).
    zruns = _zero_runs_from_bits(word.bits, horizon)
    z_sum = sum(
        map(lambda ab: (a_val ** (m_tot - m_pref[ab[0]])) * ((1 << ab[1]) - (1 << ab[0])), zruns)
    )
    a_m2 = a_val - 2
    lhs_s = (1 << horizon) * (a_m2 * y_l + c_val) - (a_val ** m_tot) * (a_m2 * x0 + c_val)
    rhs_s = c_val * z_sum
    s_unit_bad = 0 if lhs_s == rhs_s else 1

    # Exact telescoping multiplicative drift identity in log space.
    def _odd_log(t_idx: int) -> float:
        if word.bit(t_idx) == 0:
            return 0.0
        return math.log1p(float(c_val) / (float(a_val) * float(states[t_idx])))

    drift_log_lhs = float(horizon) * math.log(2.0) + math.log(float(y_l)) - (
        float(m_tot) * math.log(float(a_val)) + math.log(float(x0))
    )
    drift_log_rhs = sum(map(_odd_log, range(horizon)))
    drift_bad = 0 if abs(drift_log_lhs - drift_log_rhs) <= 1e-9 else 1
    simple_cap = (abs(c_val) * float(horizon)) / (float(a_val) * float(x0))

    rec_bad = 0
    lte_bad = 0
    v2_jump_bad = 0
    chain_rows: Tuple[Dict[str, int], ...] = ()
    baker_ratios: Tuple[float, ...] = ()
    logq_ratios: Tuple[float, ...] = ()
    alt_growth_max = 0.0
    h_peak = 0

    if a_val == 3:
        rec = verify_odd_quotient_recurrence(orb)
        rec_bad = int(rec["recurrence_violations"])
        lte_bad = int(rec["lte_v3_violations"])
        h_peak = int(rec["h_peak"])
        chain_rows = extract_odd_quotient_chain(orb)

        def _pair_metrics(idx: int) -> Tuple[int, float, float]:
            prev = chain_rows[idx - 1]
            cur = chain_rows[idx]
            u_prev = prev["u_j"]
            q_prev = prev["q_j"]
            r_j = cur["r_j"]
            u_cur = cur["u_j"]
            v2_bad = 0
            if cur["S_j"] < horizon:
                expr = (3 ** u_prev) * q_prev + c_val * ((1 << r_j) - 1)
                if expr != 0 and v2(expr) != (r_j + u_cur):
                    v2_bad = 1
            denom = max(1.0, (math.log2(float(u_prev + 2)) ** 2)) * max(
                1.0,
                math.log2(float(abs(q_prev) + 1)),
                float(r_j) + math.log2(float(abs(c_val) + 1)),
            )
            b_rat = float(r_j + u_cur) / denom
            a_prev = max(1.0, math.log2(float(max(2, abs(prev["y_Hj"]) + abs(c_val)))))
            q_rat = math.log2(float(max(1, abs(q_prev)))) / a_prev
            return (v2_bad, b_rat, q_rat)

        p_mets = tuple(map(_pair_metrics, range(1, len(chain_rows))))
        v2_jump_bad = sum(map(lambda t: t[0], p_mets))
        baker_ratios = tuple(map(lambda t: t[1], p_mets))
        logq_ratios = tuple(map(lambda t: t[2], p_mets))
        if len(chain_rows) >= 3:
            alt_vals = tuple(
                map(lambda rw: math.log2(float(max(2, abs(rw["y_Hj"])))), chain_rows)
            )
            alt_growth_max = max(
                map(lambda j: alt_vals[j + 2] / max(1.0, alt_vals[j]), range(len(alt_vals) - 2))
            )

    k_zeros = word.zero_run_count
    u_max = max(map(lambda rw: rw["u_j"], chain_rows), default=0)
    r_max = max(map(lambda rw: rw["r_j"], chain_rows), default=0)
    q_min = min(map(lambda rw: abs(rw["q_j"]), chain_rows), default=0)
    sorted_bk = sorted(baker_ratios)
    bk_med = sorted_bk[len(sorted_bk) // 2] if sorted_bk else 0.0
    bk_max = max(baker_ratios) if baker_ratios else 0.0
    b_bits = max(1, x0.bit_length() - 1)
    row: Dict[str, object] = {
        "label": label,
        "b": b_bits,
        "l_val": horizon,
        "l_over_b": round(float(horizon) / float(b_bits), 2),
        "k_zeros": k_zeros,
        "k_over_l": round(float(k_zeros) / float(max(1, horizon)), 4),
        "h_peak": h_peak,
        "h_over_l": round(float(h_peak) / float(max(1, horizon)), 4),
        "u_max": u_max,
        "r_max": r_max,
        "q_min": q_min,
        "min_logq_a": round(min(logq_ratios), 4) if logq_ratios else 0.0,
        "mean_logq_a": round(sum(logq_ratios) / float(len(logq_ratios)), 4) if logq_ratios else 0.0,
        "alt_g2_max": round(alt_growth_max, 4),
        "baker_med": round(bk_med, 4),
        "baker_max": round(bk_max, 4),
        "drift_log": round(drift_log_lhs, 5),
        "simple_cap": round(simple_cap, 5),
        "n_s_unit_terms": 2 * len(zruns) + 2,
    }
    viols = {
        "rec_viols": rec_bad,
        "lte_viols": lte_bad,
        "s_unit_id_viols": s_unit_bad,
        "drift_id_viols": drift_bad,
        "v2_jump_viols": v2_jump_bad,
    }
    return (row, viols)


def _synthetic_small_q_baker_rows() -> Tuple[Dict[str, object], ...]:
    """Measure Bugeaud-Laurent/Yu 2-adic Baker proxy on synthetic small-q near-Mersenne jumps."""
    combos = tuple(
        chain.from_iterable(
            map(
                lambda q_v: tuple(
                    chain.from_iterable(
                        map(
                            lambda u_v: tuple(map(lambda r_v: (q_v, u_v, r_v), (1, 2))),
                            (10, 20, 40, 60),
                        )
                    )
                ),
                (1, 5, 7),
            )
        )
    )

    def _eval(combo: Tuple[int, int, int]) -> Dict[str, object]:
        q_v, u_v, r_v = combo
        expr = (3 ** u_v) * q_v + ((1 << r_v) - 1)
        val2 = v2(expr)
        u_cur = val2 - r_v
        denom = max(1.0, math.log2(float(u_v + 2)) ** 2) * max(
            1.0, math.log2(float(q_v + 1)), float(r_v)
        )
        return {
            "q": q_v,
            "u": u_v,
            "r": r_v,
            "v2_expr": val2,
            "u_cur": u_cur,
            "baker_ratio": round(float(val2) / denom, 4),
        }

    return tuple(map(_eval, combos))


def wu_run_pair_baker_dynamics_profile(
    champ_l_cap: int = 600,
    max_record_bits: int = 17,
    cmp_record_bits: int = 15,
    p1_ladder: Optional[Dict[str, object]] = None,
    cmp_ladders: Optional[Tuple[Dict[str, object], ...]] = None,
) -> Dict[str, object]:
    """Audit #583 run-pair dynamics, S-unit identity, drift, and 2-adic Baker proxy on champions."""
    eff_l_cap = max(200, champ_l_cap)
    if p1_ladder is None or cmp_ladders is None:
        max_p = eff_l_cap + 4
        pow_2 = tuple(1 << t for t in range(max_p))
        pow_3 = tuple(3 ** m for m in range(max_p))
        targets = (20, 40, 60, 80, 100, 120, 150, 200)
        p1_lad, _ = _scan_wu_record_ladder(
            3, 1, 1 << max(8, max_record_bits), eff_l_cap, targets, pow_2, pow_3, "3x+1"
        )
        p5_lad, _ = _scan_wu_record_ladder(
            3, 5, 1 << max(8, min(max_record_bits, cmp_record_bits)), eff_l_cap, targets, pow_2, pow_3, "3x+5"
        )
        p13_lad, _ = _scan_wu_record_ladder(
            3, 13, 1 << max(8, min(max_record_bits, cmp_record_bits)), eff_l_cap, targets, pow_2, pow_3, "3x+13"
        )
        use_p1 = p1_lad
        use_cmp = (p5_lad, p13_lad)
    else:
        use_p1 = p1_ladder
        use_cmp = cmp_ladders

    specs = _collect_champion_specs(use_p1, use_cmp)
    res = tuple(map(_analyse_run_pair_baker_orbit, specs))
    rows = tuple(map(lambda r: r[0], res))
    viols = tuple(map(lambda r: r[1], res))
    synth_baker = _synthetic_small_q_baker_rows()
    p1_rows = tuple(filter(lambda r: str(r["label"]).startswith("3x+1@"), rows))
    return {
        "rec_viols": sum(map(lambda v: v["rec_viols"], viols)),
        "lte_viols": sum(map(lambda v: v["lte_viols"], viols)),
        "s_unit_id_viols": sum(map(lambda v: v["s_unit_id_viols"], viols)),
        "drift_id_viols": sum(map(lambda v: v["drift_id_viols"], viols)),
        "v2_jump_viols": sum(map(lambda v: v["v2_jump_viols"], viols)),
        "orbit_rows": rows,
        "synth_baker_rows": synth_baker,
        "synth_baker_max": max(map(lambda r: float(r["baker_ratio"]), synth_baker)),
        "p1_baker_max": max(map(lambda r: float(r["baker_max"]), p1_rows)) if p1_rows else 0.0,
        "p1_mean_logq_a": round(
            sum(map(lambda r: float(r["mean_logq_a"]), p1_rows)) / float(max(1, len(p1_rows))),
            4,
        ),
        "p1_mean_k_over_l": round(
            sum(map(lambda r: float(r["k_over_l"]), p1_rows)) / float(max(1, len(p1_rows))),
            4,
        ),
    }


def _safe_rad_from_factors(factors_iter: Sequence[int]) -> int:
    """Compute squarefree radical from positive integer factors without factoring huge products."""

    def _one_primes(n_val: int) -> Tuple[int, ...]:
        an = abs(n_val)
        if an <= 1:
            return ()
        return tuple(map(lambda pe: pe[0], fast_prime_factors(an)))

    prime_set = set(chain.from_iterable(map(_one_primes, factors_iter)))
    return reduce(lambda acc, p_v: acc * p_v, prime_set, 1)


def _exact_word_c_prefix(bits_int: int, length: int, a_val: int) -> Tuple[int, ...]:
    """Compute exact `(wordC(0), ..., wordC(length))` prefix tuple loop-free."""

    def _step(acc: Tuple[int, int], t_idx: int) -> Tuple[int, int]:
        c_cur, m_cur = acc
        if (bits_int >> t_idx) & 1:
            return (a_val * c_cur + (1 << t_idx), m_cur + 1)
        return (c_cur, m_cur)

    return tuple(map(lambda st: st[0], accumulate(range(length), _step, initial=(0, 0))))


def _ballot_valleys(m_pref: Tuple[int, ...], a_val: int, horizon: int) -> Tuple[int, ...]:
    """Return local ballot-surplus minima plus terminal `horizon`."""
    log2_a = math.log2(float(a_val))
    s_vals = tuple(map(lambda t_i: m_pref[t_i] * log2_a - float(t_i), range(horizon + 1)))
    mins = tuple(
        filter(
            lambda t_i: s_vals[t_i] <= s_vals[t_i - 1]
            and s_vals[t_i] <= s_vals[t_i + 1]
            and s_vals[t_i] < 1.5,
            range(1, horizon),
        )
    )
    merged = tuple(sorted(set(mins + (horizon,))))
    if len(merged) >= 5:
        return merged
    even_pts = tuple(int(round(j * horizon / 5.0)) for j in range(1, 6))
    return tuple(sorted(set(merged + even_pts)))


def _lll_valley_relation(pts: Tuple[int, ...]) -> Tuple[float, bool, int]:
    """Compute `(mink_ratio, exact_rel, eval_bad)` for a `(d+1)`-tuple of valley states."""
    d_dim = len(pts) - 1
    max_pt = max(1, max(pts))
    m_scale = max_pt + 1

    def _row(j_idx: int) -> List[int]:
        vec = [0] * (d_dim + 2)
        vec[j_idx] = 1
        vec[d_dim + 1] = m_scale * pts[j_idx]
        return vec

    red = lll_reduce(list(map(_row, range(d_dim + 1))))

    def _chk(row: List[int]) -> int:
        dot_v = sum(map(lambda j: row[j] * pts[j], range(d_dim + 1)))
        return 0 if (m_scale * dot_v == row[d_dim + 1]) else 1

    eval_bad = sum(map(_chk, red))
    kern = tuple(filter(lambda r: r[d_dim + 1] == 0 and any(v != 0 for v in r[: d_dim + 1]), red))
    if kern:
        best = min(kern, key=lambda r: sum(map(lambda v: v * v, r[: d_dim + 1])))
        is_exact = True
    else:
        nz = tuple(filter(lambda r: any(v != 0 for v in r[: d_dim + 1]), red))
        best = min(
            nz,
            key=lambda r: sum(map(lambda v: v * v, r[: d_dim + 1])) + (r[d_dim + 1] // m_scale) ** 2,
        )
        is_exact = False
    l2_norm = math.sqrt(sum(map(lambda v: v * v, best[: d_dim + 1])))
    mink_floor = float(max_pt) ** (1.0 / float(d_dim))
    return (l2_norm / max(1e-12, mink_floor), is_exact, eval_bad)


def _analyse_subspace_orbit(
    spec: Tuple[str, int, int, int, int],
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Audit theta_2+theta_3, bounded-t abc quality, resultants, valley LLL, and pairwise gcd."""
    label, a_val, c_val, x0, horizon = spec
    orb = ShortcutMap(a_val, c_val).orbit(x0, horizon)
    word = orb.word
    states = orb.states
    m_pref = tuple(accumulate(states, lambda acc, xv: acc + (xv & 1), initial=0))
    c_pref = _exact_word_c_prefix(word.bits, horizon, a_val)
    valleys = _ballot_valleys(m_pref, a_val, horizon)
    log_a = math.log(float(a_val))
    log_2 = math.log(2.0)

    def _valley_metrics(t_v: int) -> Tuple[float, Optional[float], float]:
        m_v = m_pref[t_v]
        y_v = states[t_v]
        denom = float(t_v) * log_2 + math.log(float(max(1, y_v)))
        theta_sum = (float(t_v) * log_2 + float(m_v) * log_a) / max(1e-12, denom)
        h_rat = math.log2(float(max(1, y_v))) / max(1.0, math.log2(float(max(2, x0))))
        abc_q: Optional[float] = None
        c_word = c_pref[t_v]
        if c_word > 0 and t_v <= 56 and (abs(c_val) * c_word).bit_length() <= 60:
            a_term = (1 << t_v) * y_v
            b_term = (a_val ** m_v) * x0
            c_term = abs(c_val) * c_word
            g_abc = math.gcd(a_term, math.gcd(b_term, c_term))
            if g_abc == 1:
                rad_val = _safe_rad_from_factors((2, a_val, y_v, x0, abs(c_val), c_word))
            else:
                rad_val = _safe_rad_from_factors((a_term // g_abc, b_term // g_abc, c_term // g_abc))
            top_v = max(a_term // g_abc, b_term // g_abc, c_term // g_abc)
            if top_v >= 2 and rad_val >= 2:
                abc_q = math.log(float(top_v)) / math.log(float(rad_val))
        return (theta_sum, abc_q, h_rat)

    v_mets = tuple(map(_valley_metrics, valleys))
    thetas = tuple(map(lambda vm: vm[0], v_mets))
    theta_bad = 0
    if a_val == 3 and c_val > 0:
        theta_bad = sum(
            map(
                lambda idx: 1
                if (thetas[idx] >= 2.0 and (3 ** m_pref[valleys[idx]]) > (1 << valleys[idx]))
                else 0,
                range(len(valleys)),
            )
        )
    abc_vals = tuple(map(lambda vm: vm[1], filter(lambda vm: vm[1] is not None, v_mets)))
    h_rats = tuple(map(lambda vm: vm[2], v_mets))

    # Two-valley resultant identity across consecutive valleys.
    def _res_bad(idx: int) -> int:
        t1 = valleys[idx]
        t2 = valleys[idx + 1]
        lhs = c_pref[t2] * ((1 << t1) * states[t1]) - c_pref[t1] * ((1 << t2) * states[t2])
        rhs = ((a_val ** m_pref[t1]) * c_pref[t2] - (a_val ** m_pref[t2]) * c_pref[t1]) * x0
        return 0 if lhs == rhs else 1

    res_bad = sum(map(_res_bad, range(len(valleys) - 1)))

    # Multi-valley (d+1)-dimensional LLL at d = 3 and d = 4.
    sample_v = tuple(
        valleys[int(round(j * (len(valleys) - 1) / 4.0))] for j in range(min(5, len(valleys)))
    )
    pts_d3 = (x0,) + tuple(map(lambda tv: states[tv], sample_v[:3]))
    pts_d4 = (x0,) + tuple(map(lambda tv: states[tv], sample_v[:4]))
    lll_d3, _, bad_d3 = _lll_valley_relation(pts_d3) if len(pts_d3) == 4 else (0.0, False, 0)
    lll_d4, _, bad_d4 = _lll_valley_relation(pts_d4) if len(pts_d4) == 5 else (0.0, False, 0)

    # Pairwise valley gcd-suppression.
    gcd_v = valleys[:12]
    g_pairs = tuple(combinations(gcd_v, 2))

    def _gcd_rat(pair: Tuple[int, int]) -> float:
        y1 = max(2, states[pair[0]])
        y2 = max(2, states[pair[1]])
        g_v = math.gcd(y1, y2)
        return math.log(float(g_v)) / math.log(float(min(y1, y2)))

    gcd_rats = tuple(map(_gcd_rat, g_pairs))
    b_bits = max(1, x0.bit_length() - 1)
    row: Dict[str, object] = {
        "label": label,
        "b": b_bits,
        "l_val": horizon,
        "l_over_b": round(float(horizon) / float(b_bits), 2),
        "n_valleys": len(valleys),
        "theta_max": round(max(thetas), 5),
        "theta_end": round(thetas[-1], 5),
        "abc_max": round(max(abc_vals), 4) if abc_vals else None,
        "abc_n": len(abc_vals),
        "h_rat_max": round(max(h_rats), 3),
        "lll_d3_rat": round(lll_d3, 4),
        "lll_d4_rat": round(lll_d4, 4),
        "gcd_mean": round(sum(gcd_rats) / float(max(1, len(gcd_rats))), 4),
        "gcd_max": round(max(gcd_rats), 4) if gcd_rats else 0.0,
    }
    viols = {
        "theta_viols": theta_bad,
        "resultant_viols": res_bad,
        "lll_eval_viols": bad_d3 + bad_d4,
    }
    return (row, viols)


def wu_subspace_corvaja_zannier_height_profile(
    max_record_bits: int = 17,
    cmp_record_bits: int = 15,
    champ_l_cap: int = 600,
    p1_ladder: Optional[Dict[str, object]] = None,
    cmp_ladders: Optional[Tuple[Dict[str, object], ...]] = None,
) -> Dict[str, object]:
    """Audit Subspace/CZ theta_2+theta_3, bounded-t abc quality, resultants, LLL, and valley gcds."""
    eff_l_cap = max(200, champ_l_cap)
    if p1_ladder is None or cmp_ladders is None:
        max_p = eff_l_cap + 4
        pow_2 = tuple(1 << t for t in range(max_p))
        pow_3 = tuple(3 ** m for m in range(max_p))
        targets = (20, 40, 60, 80, 100, 120, 150, 200)
        p1_lad, _ = _scan_wu_record_ladder(
            3, 1, 1 << max(8, max_record_bits), eff_l_cap, targets, pow_2, pow_3, "3x+1"
        )
        p5_lad, _ = _scan_wu_record_ladder(
            3, 5, 1 << max(8, min(max_record_bits, cmp_record_bits)), eff_l_cap, targets, pow_2, pow_3, "3x+5"
        )
        p13_lad, _ = _scan_wu_record_ladder(
            3, 13, 1 << max(8, min(max_record_bits, cmp_record_bits)), eff_l_cap, targets, pow_2, pow_3, "3x+13"
        )
        use_p1 = p1_lad
        use_cmp = (p5_lad, p13_lad)
    else:
        use_p1 = p1_ladder
        use_cmp = cmp_ladders

    specs = _collect_champion_specs(use_p1, use_cmp)
    res = tuple(map(_analyse_subspace_orbit, specs))
    rows = tuple(map(lambda r: r[0], res))
    viols = tuple(map(lambda r: r[1], res))
    p1_rows = tuple(filter(lambda r: str(r["label"]).startswith("3x+1@"), rows))
    abc_p1 = tuple(filter(lambda r: r["abc_max"] is not None, p1_rows))
    return {
        "theta_viols": sum(map(lambda v: v["theta_viols"], viols)),
        "resultant_viols": sum(map(lambda v: v["resultant_viols"], viols)),
        "lll_eval_viols": sum(map(lambda v: v["lll_eval_viols"], viols)),
        "orbit_rows": rows,
        "p1_theta_max": max(map(lambda r: float(r["theta_max"]), p1_rows)) if p1_rows else 0.0,
        "p1_abc_max": max(map(lambda r: float(r["abc_max"]), abc_p1)) if abc_p1 else 0.0,
        "p1_lll_d3_min": min(map(lambda r: float(r["lll_d3_rat"]), p1_rows)) if p1_rows else 0.0,
        "p1_gcd_mean": round(
            sum(map(lambda r: float(r["gcd_mean"]), p1_rows)) / float(max(1, len(p1_rows))),
            4,
        ),
    }


@dataclass(frozen=True)
class WuHorizonRecordAnalyzer:
    """Immutable OOP facade over Wu-horizon positive-c extinction, run-pair Baker, & CZ heights."""

    positive_c_extinction_and_record_atlas_profile = staticmethod(
        positive_c_extinction_and_record_atlas_profile
    )
    wu_run_pair_baker_dynamics_profile = staticmethod(wu_run_pair_baker_dynamics_profile)
    wu_subspace_corvaja_zannier_height_profile = staticmethod(
        wu_subspace_corvaja_zannier_height_profile
    )


__all__ = [
    "WuHorizonRecordAnalyzer",
    "positive_c_extinction_and_record_atlas_profile",
    "wu_run_pair_baker_dynamics_profile",
    "wu_subspace_corvaja_zannier_height_profile",
]

# APAF Bioinformatics | wu_horizon_record_ops.py | Approved | 2026-12-19
