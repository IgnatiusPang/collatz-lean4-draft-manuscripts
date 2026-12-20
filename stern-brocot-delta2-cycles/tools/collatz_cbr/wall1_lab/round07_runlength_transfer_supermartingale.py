"""Round 7 (Sub-wall A): 4-state run-length transfer matrix & adaptive supermartingale.

Zero-loop, Python-3.9.6-safe, `HAS_SYMPY`-guarded module auditing:
1. `word_runlength_counts` and `runlength_weight_for_word`: exact `(r=1, r=2, r=3, r>=4)` stats
   and prefix-causal edge weights cross-checked against `StratifiedBallotDAG`.
2. `radon_nikodym_boundary_cost`: `O(L^2)` `L <= 200` boundary-spike decay, sound 3-step `U_3`
   bound (`|nu_W| <= U_3 <= 1`), and Radon-Nikodym boundary cost vs `#611` `theta^m` tilting.
3. `signed_window_and_ray_pairing_runlength`: phase-preserving `1^K`-excised signed `Im` window
   and composite-ray pairings (`a in {1, 5, 7}`) with `1^K`-matched, `{1,5,17}`-excised, odd-`c`
   rescaled, `-23`, `+5`, and `1^K`-hole random controls (plus exact `50/50` Parseval checks).
4. `RunLengthTransferSupermartingaleEngine`, `RunLengthTransferSupermartingaleAnalyzer`, and
   `round07_triage_specs`.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import chain, groupby
import math
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .adelic_tree_representations import ballot_min_m
from .adelic_tree_subwall_adapters import StratifiedBallotDAG
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    CANONICAL_APER_FOILS_4,
    CANONICAL_CHAMPIONS_9,
    DEEP_PRIMITIVE_FOILS_4,
    FOIL3_SCALED_27,
    NEG1_CYCLE_POLES,
)
from .fourier_2adic import radix2_fft
from .models import ShortcutMap
from .rapid_triage import TriageHypothesisSpec, TriageMetric
from .symbolic import HAS_SYMPY
from .symbolic_triage import TransferMatrixResolvent

ROUND07_CHAMPIONS: Tuple[Tuple[int, str], ...] = CANONICAL_CHAMPIONS_9
ROUND07_CANONICAL_FOILS: Tuple[Tuple[int, int, int, str], ...] = CANONICAL_APER_FOILS_4
ROUND07_DEEP_PRIMITIVE_FOILS: Tuple[Tuple[int, int, int, str], ...] = DEEP_PRIMITIVE_FOILS_4
FOIL3_SCALED_CONTROL: Tuple[int, int, int, str] = FOIL3_SCALED_27
EXC_NEG1_CYCLE: frozenset = NEG1_CYCLE_POLES
_REGIMES_SWEEP: Tuple[Tuple[str, int, float, float, float, float, int | None], ...] = (
    ("no00_unw", 1, 0.0, 0.0, 0.0, 1.0, None),
    ("no000_unw", 2, 1.0, 0.0, 0.0, 1.0, None),
    ("no000_super_z070", 2, 0.70, 0.0, 0.0, 1.0, None),
    ("no000_super_z050", 2, 0.50, 0.0, 0.0, 1.0, None),
    ("no000_theta_tilt", 2, 1.0, 0.0, 0.0, 1.25, None),
    ("no000_adapt_h4", 2, 0.50, 0.0, 0.0, 1.0, 4),
    ("no000_adapt_h8", 2, 0.50, 0.0, 0.0, 1.0, 8),
    ("no0000_unw", 3, 1.0, 1.0, 0.0, 1.0, None),
    ("no0000_pure_z3", 3, 1.0, 0.10, 0.0, 1.0, None),
    ("no0000_super_z030_050", 3, 0.30, 0.50, 0.0, 1.0, None),
    ("no0000_adapt_h4", 3, 0.30, 0.50, 0.0, 1.0, 4),
)


def word_runlength_counts(bits: Sequence[int]) -> Tuple[int, int, int, int, int, int]:
    """Return `(k_r1, k_r2, k_r3, k_r4plus, max_r, k00_overlap)` for a binary parity word."""
    zero_runs = tuple(map(lambda kg: len(tuple(kg[1])), filter(lambda kg: kg[0] == 0, groupby(bits))))
    if not zero_runs:
        return (0, 0, 0, 0, 0, 0)
    k1 = sum(map(lambda r: 1 if r == 1 else 0, zero_runs))
    k2 = sum(map(lambda r: 1 if r == 2 else 0, zero_runs))
    k3 = sum(map(lambda r: 1 if r == 3 else 0, zero_runs))
    k4p = sum(map(lambda r: 1 if r >= 4 else 0, zero_runs))
    return (k1, k2, k3, k4p, max(zero_runs), sum(map(lambda r: r - 1, zero_runs)))


def runlength_weight_for_word(
    bits: Sequence[int],
    z2: float = 1.0,
    z3: float = 1.0,
    z4: float = 1.0,
    y_tilt: float = 1.0,
    a_val: int = 3,
    height_layer_h: int | None = None,
) -> float:
    """Compute exact prefix-causal 4-state run-length weight matching `StratifiedBallotDAG`."""
    n_len = len(bits)
    m_mins = (0,) + tuple(map(lambda t_v: ballot_min_m(t_v, a_val), range(1, n_len + 1)))

    def _step(acc: Tuple[int, int, float], t_b: Tuple[int, int]) -> Tuple[int, int, float]:
        t_v, bit = t_b
        m_v, zr, wt = acc
        if wt <= 0.0:
            return (m_v + bit, 0 if bit == 1 else min(3, zr + 1), 0.0)
        if bit == 1:
            return (m_v + 1, 0, wt * float(y_tilt))
        h_above = m_v - m_mins[t_v]
        if zr == 0 or (height_layer_h is not None and h_above > height_layer_h):
            ew = 1.0
        elif zr == 1:
            ew = float(z2)
        else:
            ew = float(z3) if zr == 2 else float(z4)
        return (m_v, min(3, zr + 1), wt * ew)

    return float(reduce(_step, enumerate(bits), (0, 0, 1.0))[2])


def _mean_logw_on_boundary_dp(
    dag: StratifiedBallotDAG,
    z2: float,
    z3: float,
    z4: float,
    y_tilt: float,
    height_layer_h: int | None,
) -> float:
    """Exact uniform-measure mean `E_{unw, bd}[log W(w)]` on `m == m_min(L)` via 4-state DP."""
    eff_l = dag.horizon_l
    z_cap = dag.max_zero_run_len
    m_mins = tuple(map(lambda lay: lay.m_min, dag.layers))
    ly = math.log(max(1e-300, float(y_tilt)))

    def _edge_lw(m_v: int, zr: int, m_lc: int) -> float:
        if zr == 0 or (height_layer_h is not None and (m_v - m_lc) > height_layer_h):
            return 0.0
        val = float(z2) if zr == 1 else (float(z3) if zr == 2 else float(z4))
        return math.log(max(1e-300, val))

    def _fwd(cur: Dict[Tuple[int, int], Tuple[float, float]], t_v: int) -> Dict[Tuple[int, int], Tuple[float, float]]:
        m_lc, m_ln = m_mins[t_v], m_mins[t_v + 1]
        def _em(kv: Tuple[Tuple[int, int], Tuple[float, float]]) -> Tuple[Tuple[Tuple[int, int], Tuple[float, float]], ...]:
            (m_v, zr), (cnt, lsum) = kv
            out0: Tuple[Tuple[Tuple[int, int], Tuple[float, float]], ...] = ()
            if m_v >= m_ln and (z_cap is None or zr + 1 <= z_cap):
                out0 = (((m_v, min(3, zr + 1)), (cnt, lsum + cnt * _edge_lw(m_v, zr, m_lc))),)
            out1 = (((m_v + 1, 0), (cnt, lsum + cnt * ly)),) if (m_v + 1) >= m_ln else ()
            return out0 + out1
        pairs = sorted(chain.from_iterable(map(_em, cur.items())), key=lambda p: p[0])
        def _agg_grp(kg: Tuple[Tuple[int, int], object]) -> Tuple[Tuple[int, int], Tuple[float, float]]:
            grp = tuple(kg[1])  # type: ignore[arg-type]
            return (kg[0], (sum(map(lambda p: p[1][0], grp)), sum(map(lambda p: p[1][1], grp))))
        return dict(map(_agg_grp, groupby(pairs, key=lambda p: p[0])))

    end_d = reduce(_fwd, range(eff_l), {(0, 0): (1.0, 0.0)})
    m_end = m_mins[eff_l]
    bd_items = tuple(filter(lambda kv: kv[0][0] == m_end, end_d.items()))
    tot_c = sum(map(lambda kv: kv[1][0], bd_items))
    tot_s = sum(map(lambda kv: kv[1][1], bd_items))
    return (tot_s / tot_c) if tot_c > 0.0 else 0.0


def radon_nikodym_boundary_cost(
    horizon_l: int,
    max_zero_run_len: int | None,
    z2: float,
    z3: float,
    z4: float,
    y_tilt: float,
    gap_from_m0: int = 4,
    height_layer_h: int | None = None,
) -> Dict[str, object]:
    """Audit `|nu_W(r_spike)| <= U_3 <= 1`, boundary density, and RN boundary cost."""
    dag = StratifiedBallotDAG.build(horizon_l, 3, 1, max_zero_run_len=max_zero_run_len)
    m0 = ballot_min_m(horizon_l, 3)
    r_spike = (3 ** max(0, m0 - gap_from_m0)) % (1 << horizon_l)
    nu_w, bd_frac_w, log_z = dag.exact_runlength_weighted_fourier(
        r_spike, z2=z2, z3=z3, z4=z4, y_tilt=y_tilt, height_layer_h=height_layer_h
    )
    u3_val = dag.eval_adaptive_u3_runlength(
        r_spike, z2=z2, z3=z3, z4=z4, y_tilt=y_tilt, height_layer_h=height_layer_h
    )
    nu_abs = abs(nu_w)
    sound_viol = 0 if (nu_abs <= u3_val + 1e-10 and u3_val <= 1.0 + 1e-10) else 1
    mean_bd_lw = _mean_logw_on_boundary_dp(dag, z2, z3, z4, y_tilt, height_layer_h)
    rn_cost = (log_z - mean_bd_lw) / float(horizon_l)
    return {
        "L": int(horizon_l), "r_spike_gap": int(gap_from_m0),
        "bd_frac_unw": round(dag.boundary_slice_fraction(), 8),
        "bd_frac_w": round(bd_frac_w, 8),
        "nu_abs": round(nu_abs, 8), "u3_bound": round(u3_val, 8),
        "log_z_per_l": round(log_z / float(horizon_l), 6),
        "mean_bd_lw_per_l": round(mean_bd_lw / float(horizon_l), 6),
        "rn_cost_per_l": round(rn_cost, 6),
        "sound_viol": sound_viol,
    }


def _weighted_odd_win_fourier(mod_l: int, odd_count: int) -> Tuple[complex, ...]:
    """Exact FFT of normalised odd-window indicator `1_{z in {1, 3, ..., 2*odd_count-1}} / mod_l`."""
    buf = [0.0j] * mod_l
    inv_m = 1.0 / float(mod_l)
    def _mark(arr: list, j: int) -> list:
        arr[2 * j + 1] = complex(inv_m, 0.0)
        return arr
    return radix2_fft(tuple(reduce(_mark, range(odd_count), buf)))


def _eval_weighted_spectrum(
    zs: Sequence[int],
    ws: Sequence[float],
    w_hat: Tuple[complex, ...],
    mod_l: int,
    w_cap: int,
    ray_as: Sequence[int] = (1, 5, 7),
) -> Dict[str, object]:
    """Return weighted signed `Im` window pairing, `50/50` Parseval err, & ray `Im` sums."""
    tot_w = sum(ws)
    if not zs or tot_w <= 0.0:
        return {"n": 0, "im_pair": 0.0, "re_pair": 0.0, "low_z_prob": 0.0, "parseval_err": 0.0, "eq50_err": 0.0, "ray_im_sum": 0.0, "fft": (0.0j,) * mod_l}
    buf = [0.0] * mod_l
    def _add(arr: list, zw: Tuple[int, float]) -> list:
        arr[zw[0] & (mod_l - 1)] += zw[1]
        return arr
    filled = tuple(map(complex, reduce(_add, zip(zs, ws), buf)))
    raw_fft = radix2_fft(filled)
    inv_t = 1.0 / tot_w
    mu_hat = tuple(map(lambda v: v * inv_t, raw_fft))
    re_pair = sum(map(lambda i: w_hat[i].real * mu_hat[i].real, range(1, mod_l)))
    im_pair = -sum(map(lambda i: w_hat[i].imag * mu_hat[i].imag, range(1, mod_l)))
    dc_term = w_hat[0].real * mu_hat[0].real
    low_p = sum(map(lambda zw: zw[1] if (zw[0] < w_cap and (zw[0] & 1) == 1) else 0.0, zip(zs, ws))) * inv_t
    p_err = abs((dc_term + re_pair - im_pair) - low_p)
    re_e = sum(map(lambda v: v.real * v.real, mu_hat))
    im_e = sum(map(lambda v: v.imag * v.imag, mu_hat))
    eq_err = abs(re_e - im_e) / max(1e-15, re_e + im_e)
    ord_est = 1 << max(1, (mod_l.bit_length() - 3))
    ray_freqs = tuple(sorted(set(chain.from_iterable(map(lambda a_v: tuple(map(lambda v: (a_v * pow(3, v, mod_l)) % mod_l, range(ord_est))), ray_as)))))
    ray_im = sum(map(lambda r_v: -w_hat[r_v].imag * mu_hat[r_v].imag, ray_freqs))
    return {"n": len(zs), "im_pair": im_pair, "re_pair": re_pair, "low_z_prob": low_p, "parseval_err": p_err, "eq50_err": eq_err, "ray_im_sum": ray_im, "fft": mu_hat}


def _filter_weighted_leaves(
    leaves: Sequence[PrunedTreeNode],
    max_zero_run_len: int | None,
    z2: float,
    z3: float,
    z4: float,
    y_tilt: float = 1.0,
) -> Tuple[Tuple[PrunedTreeNode, float], ...]:
    """Keep leaves satisfying `max_r <= max_zero_run_len` and attach exact positive weight."""
    def _pair(nd: PrunedTreeNode) -> Tuple[PrunedTreeNode, float] | None:
        bits = nd.coord.word_bits
        if max_zero_run_len is not None and word_runlength_counts(bits)[4] > max_zero_run_len:
            return None
        wt = runlength_weight_for_word(bits, z2=z2, z3=z3, z4=z4, y_tilt=y_tilt)
        return (nd, wt) if wt > 0.0 else None
    return tuple(filter(lambda p: p is not None, map(_pair, leaves)))  # type: ignore[arg-type]


def _is_aperiodic_node(nd: PrunedTreeNode, c_val: int) -> bool:
    if c_val == 1:
        return not all(map(lambda b: b == 1, nd.coord.word_bits))
    if c_val == -1:
        st = ShortcutMap(3, -1).orbit(nd.coord.z_address, len(nd.coord.word_bits)).states
        return (len(set(st)) == len(st)) and (not any(map(lambda s: s in EXC_NEG1_CYCLE, st)))
    st = ShortcutMap(3, c_val).orbit(nd.coord.z_address, len(nd.coord.word_bits)).states
    return len(set(st)) == len(st)


def signed_window_and_ray_pairing_runlength(
    horizon_l: int,
    max_zero_run_len: int | None,
    z2: float,
    z3: float,
    z4: float,
    seed: int = 42,
    include_extra_foils: bool = True,
) -> Dict[str, object]:
    """Evaluate weighted signed `Im` window & composite-ray pairings across all controls."""
    mod_l = 1 << horizon_l
    k_exc = max(2, horizon_l // 2)
    w_cap = (1 << k_exc) - 1
    odd_cnt = len(range(1, w_cap, 2))
    w_hat = _weighted_odd_win_fourier(mod_l, odd_cnt)

    pos_all = _filter_weighted_leaves(ExactAdelicPrunedTree.build(horizon_l, 3, 1).leaves, max_zero_run_len, z2, z3, z4)
    neg_all = _filter_weighted_leaves(ExactAdelicPrunedTree.build(horizon_l, 3, -1).leaves, max_zero_run_len, z2, z3, z4)
    p_raw = _eval_weighted_spectrum(tuple(map(lambda p: p[0].coord.z_address, pos_all)), tuple(map(lambda p: p[1], pos_all)), w_hat, mod_l, w_cap)
    n_raw = _eval_weighted_spectrum(tuple(map(lambda p: p[0].coord.z_address, neg_all)), tuple(map(lambda p: p[1], neg_all)), w_hat, mod_l, w_cap)
    refl_err = max(map(lambda i: abs(p_raw["fft"][i] - n_raw["fft"][i].conjugate()), range(mod_l))) if pos_all else 0.0  # type: ignore[index]
    refl_viol = 0 if refl_err < 1e-10 else 1
    eq_viol = 0 if (float(p_raw["eq50_err"]) < 1e-10 and float(n_raw["eq50_err"]) < 1e-10) else 1
    p_viol = 0 if (float(p_raw["parseval_err"]) < 1e-10 and float(n_raw["parseval_err"]) < 1e-10) else 1

    not_1k = lambda p: not all(map(lambda b: b == 1, p[0].coord.word_bits[:k_exc]))
    pos_1k = tuple(filter(not_1k, pos_all))
    neg_1k = tuple(filter(not_1k, neg_all))
    neg_ap = tuple(filter(lambda p: _is_aperiodic_node(p[0], -1), neg_all))
    pos_1k_z = tuple(map(lambda p: p[0].coord.z_address, pos_1k))
    pos_1k_w = tuple(map(lambda p: p[1], pos_1k))
    p_exc = _eval_weighted_spectrum(pos_1k_z, pos_1k_w, w_hat, mod_l, w_cap)
    n_1k = _eval_weighted_spectrum(tuple(map(lambda p: p[0].coord.z_address, neg_1k)), tuple(map(lambda p: p[1], neg_1k)), w_hat, mod_l, w_cap)
    n_ap = _eval_weighted_spectrum(tuple(map(lambda p: p[0].coord.z_address, neg_ap)), tuple(map(lambda p: p[1], neg_ap)), w_hat, mod_l, w_cap)
    n_resc = _eval_weighted_spectrum(tuple(map(lambda p: (mod_l - p[0].coord.z_address) % mod_l, neg_ap)), tuple(map(lambda p: p[1], neg_ap)), w_hat, mod_l, w_cap)

    pool = tuple(range(w_cap, mod_l, 2))
    rng = random.Random(seed + horizon_l * 131 + int(round(z2 * 100)))
    rnd_z = tuple(sorted(rng.sample(pool, min(len(pos_1k_z), len(pool)))))
    rnd_s = _eval_weighted_spectrum(rnd_z, pos_1k_w[: len(rnd_z)], w_hat, mod_l, w_cap)

    out: Dict[str, object] = {
        "L": horizon_l, "K": k_exc, "n_pos_1k": len(pos_1k), "n_neg_1k": len(neg_1k),
        "n_neg_aper": len(neg_ap), "refl_err": round(refl_err, 13),
        "eq50_err": round(float(p_raw["eq50_err"]), 13),
        "exact_viols": refl_viol + eq_viol + p_viol,
        "pos_raw_im": round(float(p_raw["im_pair"]), 8), "neg_raw_im": round(float(n_raw["im_pair"]), 8),
        "pos_1k_im": round(float(p_exc["im_pair"]), 8), "neg_1k_im": round(float(n_1k["im_pair"]), 8),
        "neg_aper_im": round(float(n_ap["im_pair"]), 8), "neg_resc_im": round(float(n_resc["im_pair"]), 8),
        "rnd_1k_im": round(float(rnd_s["im_pair"]), 8),
        "pos_1k_ray_im": round(float(p_exc["ray_im_sum"]), 8), "neg_1k_ray_im": round(float(n_1k["ray_im_sum"]), 8),
        "neg_aper_ray_im": round(float(n_ap["ray_im_sum"]), 8), "neg_resc_ray_im": round(float(n_resc["ray_im_sum"]), 8),
        "rnd_1k_ray_im": round(float(rnd_s["ray_im_sum"]), 8),
        "gap_pos_minus_n1k": round(float(p_exc["im_pair"]) - float(n_1k["im_pair"]), 8),
        "gap_pos_minus_rnd": round(float(p_exc["im_pair"]) - float(rnd_s["im_pair"]), 8),
    }
    if include_extra_foils:
        f23_ap = tuple(filter(lambda p: _is_aperiodic_node(p[0], -23), _filter_weighted_leaves(ExactAdelicPrunedTree.build(horizon_l, 3, -23).leaves, max_zero_run_len, z2, z3, z4)))
        p5_ap = tuple(filter(lambda p: _is_aperiodic_node(p[0], 5), _filter_weighted_leaves(ExactAdelicPrunedTree.build(horizon_l, 3, 5).leaves, max_zero_run_len, z2, z3, z4)))
        s_f23 = _eval_weighted_spectrum(tuple(map(lambda p: p[0].coord.z_address, f23_ap)), tuple(map(lambda p: p[1], f23_ap)), w_hat, mod_l, w_cap)
        s_p5 = _eval_weighted_spectrum(tuple(map(lambda p: p[0].coord.z_address, p5_ap)), tuple(map(lambda p: p[1], p5_ap)), w_hat, mod_l, w_cap)
        out["f23_aper_im"] = round(float(s_f23["im_pair"]), 8)
        out["p5_aper_im"] = round(float(s_p5["im_pair"]), 8)
        out["f23_aper_ray_im"] = round(float(s_f23["ray_im_sum"]), 8)
        out["p5_aper_ray_im"] = round(float(s_p5["ray_im_sum"]), 8)
    return out


def _orbit_runlength_row(a_val: int, c_val: int, x0: int, label: str, max_l: int) -> Dict[str, object]:
    """Compute exact `(k_2/L, k_3/L, k_{4+}/L, max_r)` on strictly aperiodic prefix of orbit."""
    orb = ShortcutMap(a_val, c_val).orbit(x0, max_l)
    bd = min(max_l, orb.ballot_depth)
    seen_pos = tuple(map(lambda i: len(set(orb.states[: i + 1])) == (i + 1), range(1, bd + 1)))
    first_rep = next(filter(lambda i: not seen_pos[i], range(len(seen_pos))), len(seen_pos))
    eff_l = max(1, first_rep + 1 if first_rep > 0 else bd)
    eff_l = min(eff_l, bd)
    bits = tuple(map(orb.word.bit, range(eff_l)))
    k1, k2, k3, k4p, max_r, k00 = word_runlength_counts(bits)
    denom = float(max(1, eff_l))
    return {
        "label": label, "c": int(c_val), "L": int(eff_l), "b_bits": abs(int(x0)).bit_length(),
        "k1": k1, "k2": k2, "k3": k3, "k4p": k4p, "max_r": max_r, "k00": k00,
        "rho2": round(float(k2) / denom, 5), "rho3": round(float(k3) / denom, 5),
        "rho4p": round(float(k4p) / denom, 5), "rho_00": round(float(k00) / denom, 5),
        "in_no000": bool(max_r <= 2), "in_no0000": bool(max_r <= 3),
    }


@dataclass(frozen=True)
class RunLengthTransferSupermartingaleConfig:
    """Configuration for Round 7 4-state run-length transfer & supermartingale audits."""

    dag_horizons: Tuple[int, ...] = (20, 40, 80, 120, 160, 200)
    tree_horizons: Tuple[int, ...] = (7, 8, 9, 10, 11, 12, 13, 14)
    parity_l: int = 10
    max_orbit_l: int = 240
    seed: int = 42
    include_deep_foils: bool = True


@dataclass(frozen=True)
class RunLengthTransferSupermartingaleReport:
    """Full Round 7 report across 4-state SymPy, `L <= 200` DAG, tree `Im` pairing, & orbits."""

    symbolic_4state: Dict[str, object]
    parity_viols: int
    dag_sweep_rows: Tuple[Dict[str, object], ...]
    tree_im_rows: Tuple[Dict[str, object], ...]
    orbit_rows: Tuple[Dict[str, object], ...]
    separates_champions_from_foils: bool
    exact_viols: int
    collatz_conjecture_closed: bool = False

    def to_dict(self) -> Dict[str, object]:
        return {
            "symbolic_4state": dict(self.symbolic_4state),
            "parity_viols": self.parity_viols,
            "dag_sweep_rows": list(self.dag_sweep_rows),
            "tree_im_rows": list(self.tree_im_rows),
            "orbit_rows": list(self.orbit_rows),
            "separates_champions_from_foils": self.separates_champions_from_foils,
            "exact_viols": self.exact_viols,
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class RunLengthTransferSupermartingaleEngine:
    """Executes all 4 Round 7 Sub-wall A audits with zero imperative loops."""

    @staticmethod
    def run_all(cfg: RunLengthTransferSupermartingaleConfig | None = None) -> RunLengthTransferSupermartingaleReport:
        c = cfg if cfg is not None else RunLengthTransferSupermartingaleConfig()
        sym4 = TransferMatrixResolvent.analyse_four_state_runlength()

        # Audit 1: exact parity cross-check between 4-state DAG and brute-force tree leaves at parity_l.
        p_l = int(c.parity_l)
        pos_leaves = ExactAdelicPrunedTree.build(p_l, 3, 1).leaves
        r_chk = (3 ** max(0, ballot_min_m(p_l, 3) - 3)) % (1 << p_l)
        def _chk_parity(spec: Tuple[int | None, float, float, float, float, int | None]) -> int:
            z_cap, z2, z3, z4, yt, hl = spec
            dag = StratifiedBallotDAG.build(p_l, 3, 1, max_zero_run_len=z_cap)
            nu_dag, bd_dag, lz_dag = dag.exact_runlength_weighted_fourier(r_chk, z2=z2, z3=z3, z4=z4, y_tilt=yt, height_layer_h=hl)
            u3_dag = dag.eval_adaptive_u3_runlength(r_chk, z2=z2, z3=z3, z4=z4, y_tilt=yt, height_layer_h=hl)
            m0 = ballot_min_m(p_l, 3)
            kept = tuple(filter(lambda nd: z_cap is None or word_runlength_counts(nd.coord.word_bits)[4] <= z_cap, pos_leaves))
            wts = tuple(map(lambda nd: runlength_weight_for_word(nd.coord.word_bits, z2=z2, z3=z3, z4=z4, y_tilt=yt, height_layer_h=hl), kept))
            tot_w = sum(wts)
            if tot_w <= 0.0:
                return 0
            ang_s = 2.0 * math.pi / float(1 << p_l)
            nu_bf = sum(map(lambda nw: nw[1] * cmath.rect(1.0, ang_s * float((r_chk * nw[0].coord.z_address) % (1 << p_l))), zip(kept, wts)), 0.0j) / tot_w
            bd_bf = sum(map(lambda nw: nw[1] if sum(nw[0].coord.word_bits) == m0 else 0.0, zip(kept, wts))) / tot_w
            lz_bf = math.log(tot_w)
            ok = (abs(nu_dag - nu_bf) < 1e-10) and (abs(bd_dag - bd_bf) < 1e-10) and (abs(lz_dag - lz_bf) < 1e-10) and (abs(nu_dag) <= u3_dag + 1e-10)
            return 0 if ok else 1

        parity_specs: Tuple[Tuple[int | None, float, float, float, float, int | None], ...] = (
            (1, 0.0, 0.0, 0.0, 1.0, None), (2, 1.0, 0.0, 0.0, 1.0, None),
            (2, 0.70, 0.0, 0.0, 1.0, None), (2, 0.50, 0.0, 0.0, 1.0, 2),
            (3, 0.30, 0.50, 0.0, 1.0, None), (None, 0.60, 0.40, 0.25, 1.15, None),
        )
        par_viols = sum(map(_chk_parity, parity_specs))

        # Audit 2: L <= 200 subshift sweep + adaptive U_3 soundness + RN boundary costs.
        sweep_jobs = tuple(chain.from_iterable(map(lambda reg: tuple(map(lambda lv: (reg, lv), c.dag_horizons)), _REGIMES_SWEEP)))
        def _run_sweep(job: Tuple[Tuple[str, int, float, float, float, float, int | None], int]) -> Dict[str, object]:
            (name, z_cap, z2, z3, z4, yt, hl), lv = job
            row = radon_nikodym_boundary_cost(lv, z_cap, z2, z3, z4, yt, gap_from_m0=4, height_layer_h=hl)
            row["regime"] = name
            return row
        dag_rows = tuple(map(_run_sweep, sweep_jobs))

        # Audit 3: Phase-preserving 1^K-excised signed Im window & ray pairing across tree_horizons.
        tree_cfgs: Tuple[Tuple[str, int, float, float, float], ...] = (
            ("no000_unw", 2, 1.0, 0.0, 0.0), ("no000_z070", 2, 0.70, 0.0, 0.0),
            ("no0000_unw", 3, 1.0, 1.0, 0.0), ("no0000_z030_050", 3, 0.30, 0.50, 0.0),
        )
        tree_jobs = tuple(chain.from_iterable(map(lambda tc: tuple(map(lambda lv: (tc, lv), c.tree_horizons)), tree_cfgs)))
        def _run_tree(job: Tuple[Tuple[str, int, float, float, float], int]) -> Dict[str, object]:
            (name, z_cap, z2, z3, z4), lv = job
            row = signed_window_and_ray_pairing_runlength(lv, z_cap, z2, z3, z4, seed=c.seed, include_extra_foils=(lv <= 14))
            row["regime"] = name
            return row
        tree_rows = tuple(map(_run_tree, tree_jobs))

        # Audit 4: Real-orbit (k_2/L, k_3/L, k_{4+}/L, max_r) pinch across champions & foils.
        champ_rows = tuple(map(lambda xl: _orbit_runlength_row(3, 1, xl[0], xl[1], c.max_orbit_l), ROUND07_CHAMPIONS))
        foil_list = ROUND07_CANONICAL_FOILS + (ROUND07_DEEP_PRIMITIVE_FOILS if c.include_deep_foils else ()) + (FOIL3_SCALED_CONTROL,)
        foil_rows = tuple(map(lambda acxl: _orbit_runlength_row(acxl[0], acxl[1], acxl[2], acxl[3], c.max_orbit_l), foil_list))
        orbit_rows = champ_rows + foil_rows
        aper_foils = tuple(filter(lambda r: r["label"] != FOIL3_SCALED_CONTROL[3], foil_rows))
        c_max_r2 = max(map(lambda r: float(r["rho2"]), champ_rows))
        c_min_r2 = min(map(lambda r: float(r["rho2"]), champ_rows))
        f_max_r2 = max(map(lambda r: float(r["rho2"]), aper_foils))
        f_min_r2 = min(map(lambda r: float(r["rho2"]), aper_foils))
        sep = (c_max_r2 < f_min_r2) or (c_min_r2 > f_max_r2)

        tot_viols = (
            sym4.exact_viols + par_viols
            + sum(map(lambda r: int(r["sound_viol"]), dag_rows))  # type: ignore[arg-type]
            + sum(map(lambda r: int(r["exact_viols"]), tree_rows))  # type: ignore[arg-type]
        )
        return RunLengthTransferSupermartingaleReport(
            symbolic_4state=sym4.to_dict(), parity_viols=par_viols,
            dag_sweep_rows=dag_rows, tree_im_rows=tree_rows, orbit_rows=orbit_rows,
            separates_champions_from_foils=sep, exact_viols=tot_viols,
        )


class RunLengthTransferSupermartingaleAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 7 4-state run-length transfer & supermartingale audits."""

    def _default_config(self) -> RunLengthTransferSupermartingaleConfig:
        return RunLengthTransferSupermartingaleConfig()

    def _run_engine(self, config: object) -> object:
        return RunLengthTransferSupermartingaleEngine.run_all(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round07_runlength_transfer_supermartingale"


def _eval_r07_u3_spike(horizon_l: int, _p: object, _n: object, _z: object) -> TriageMetric:
    row = radon_nikodym_boundary_cost(horizon_l, 2, 0.70, 0.0, 0.0, 1.0, gap_from_m0=4)
    u3 = float(row["u3_bound"])  # type: ignore[arg-type]
    # Word-only adaptive U_3 is provably Foil-1a symmetric (`+1 == -1`).
    return TriageMetric(horizon_l, u3, u3, u3, 0.0, {"exact_viols": int(row["sound_viol"])})  # type: ignore[arg-type]


def _eval_r07_im_pair(
    horizon_l: int,
    max_z: int,
    z2: float,
    z3: float,
    z4: float,
) -> TriageMetric:
    row = signed_window_and_ray_pairing_runlength(horizon_l, max_z, z2, z3, z4, seed=42, include_extra_foils=False)
    return TriageMetric(
        horizon_l,
        float(row["pos_1k_ray_im"]),  # type: ignore[arg-type]
        float(row["neg_1k_ray_im"]),  # type: ignore[arg-type]
        float(row["rnd_1k_ray_im"]),  # type: ignore[arg-type]
        0.0,
        {
            "exact_viols": int(row["exact_viols"]),  # type: ignore[arg-type]
            "pos_1k_im": row["pos_1k_im"], "neg_1k_im": row["neg_1k_im"],
            "neg_aper_ray_im": row["neg_aper_ray_im"], "neg_resc_ray_im": row["neg_resc_ray_im"],
        },
    )


def round07_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return Round 7 rapid-triage specs for Sub-wall A (`round07`)."""
    return (
        TriageHypothesisSpec(
            hypothesis_id="R07-U3-SPIKE-NO000", subwall="A",
            description="Adaptive 3-step U_3(3^{m_0-4}) on supercritical tilted 000-free (z2=0.70)",
            preserves_phase=True, target_direction="smaller",
            eval_fn=_eval_r07_u3_spike,
        ),
        TriageHypothesisSpec(
            hypothesis_id="R07-NO000-EXC-IM-PAIR", subwall="A",
            description="1^K-excised signed Im composite-ray pairing (a=1,5,7) on tilted 000-free (z2=0.70)",
            preserves_phase=True, target_direction="smaller",
            eval_fn=lambda lv, _p, _n, _z: _eval_r07_im_pair(lv, 2, 0.70, 0.0, 0.0),
        ),
        TriageHypothesisSpec(
            hypothesis_id="R07-NO0000-EXC-IM-PAIR", subwall="A",
            description="1^K-excised signed Im composite-ray pairing (a=1,5,7) on tilted 0000-free (z2=0.30, z3=0.50)",
            preserves_phase=True, target_direction="smaller",
            eval_fn=lambda lv, _p, _n, _z: _eval_r07_im_pair(lv, 3, 0.30, 0.50, 0.0),
        ),
    )


__all__ = [
    "FOIL3_SCALED_CONTROL", "ROUND07_CANONICAL_FOILS", "ROUND07_CHAMPIONS",
    "ROUND07_DEEP_PRIMITIVE_FOILS", "RunLengthTransferSupermartingaleAnalyzer",
    "RunLengthTransferSupermartingaleConfig", "RunLengthTransferSupermartingaleEngine",
    "RunLengthTransferSupermartingaleReport", "radon_nikodym_boundary_cost",
    "round07_triage_specs", "runlength_weight_for_word",
    "signed_window_and_ray_pairing_runlength", "word_runlength_counts",
]

# APAF Bioinformatics | round07_runlength_transfer_supermartingale.py | Approved | 2026-12-21
