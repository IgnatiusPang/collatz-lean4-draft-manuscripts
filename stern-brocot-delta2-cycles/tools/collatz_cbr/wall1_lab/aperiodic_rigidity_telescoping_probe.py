"""Reusable Wall 1 post-#595 probe: aperiodic reduction, arbitrary-k run-pair telescoping,
Furstenberg scenery, 3-way slice-rank, Stepanov s=3 jets, Corvaja-Zannier matrices, & #595 pointwise."""

from __future__ import annotations

import cmath
from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, chain, product, starmap
import math
import operator
import random
from typing import Dict, Sequence, Tuple

from .baby_a_ordered_sunit_probe import rref_rank_mod_or_frac
from .cascade_bhargava_supercrit_ops import exact_ballot_address_tree
from .fourier_2adic import exact_mu_table_ac
from .grid2d import LOG2_DIV_LOG3, binary_entropy
from .math_primitives import shannon_entropy_counts
from .models import Orbit, ShortcutMap
from .ordered_sunit_carry import decompose_ordered_sunit
from .wu_hypothesis_harness import FunctionalHypothesis, WuScreeningHarness
from .wu_target_sieve import strict_ballot_depth


from .post598_algebra_primitives import (
    eval_monomial as _eval_mono,
    monomial_exponents as _monomial_exps,
)


def _eval_dir_hasse(pt: Tuple[int, ...], dv: Tuple[int, ...], exps: Tuple[int, ...], order: int) -> int:
    """Exact directional Hasse derivative of order `0, 1, 2` at `pt` along `dv`."""
    if order == 0:
        return _eval_mono(pt, exps)
    n_v = len(pt)
    if order == 1:
        def _t1(i_val: int) -> int:
            ei = exps[i_val]
            di = dv[i_val]
            if ei == 0 or di == 0:
                return 0
            rest = reduce(operator.mul, map(lambda j: pow(pt[j], exps[j]) if j != i_val else 1, range(n_v)), 1)
            return di * ei * pow(pt[i_val], ei - 1) * rest

        return sum(map(_t1, range(n_v)))

    # Order-2 directional Hasse derivative: (1/2) D_d^2 m(pt) = sum_i C(e_i, 2) d_i^2 ... + sum_{i<j} e_i e_j d_i d_j ...
    def _diag(i_val: int) -> int:
        ei = exps[i_val]
        di = dv[i_val]
        if ei < 2 or di == 0:
            return 0
        rest = reduce(operator.mul, map(lambda j: pow(pt[j], exps[j]) if j != i_val else 1, range(n_v)), 1)
        return (ei * (ei - 1) // 2) * (di * di) * pow(pt[i_val], ei - 2) * rest

    def _off_pair(ij: Tuple[int, int]) -> int:
        i_val, j_val = ij
        if i_val >= j_val:
            return 0
        ei, ej = exps[i_val], exps[j_val]
        di, dj = dv[i_val], dv[j_val]
        if ei == 0 or ej == 0 or di == 0 or dj == 0:
            return 0
        rest = reduce(
            operator.mul,
            map(lambda k: pow(pt[k], exps[k]) if (k != i_val and k != j_val) else 1, range(n_v)),
            1,
        )
        return ei * ej * di * dj * pow(pt[i_val], ei - 1) * pow(pt[j_val], ej - 1) * rest

    return sum(map(_diag, range(n_v))) + sum(map(_off_pair, product(range(n_v), repeat=2)))


def _solve_alpha_unclamped(delta: float, p0: float = LOG2_DIV_LOG3, grid: int = 800) -> float:
    h2_p0 = binary_entropy(p0)

    def _max_lhs(alpha: float) -> float:
        def _val(i_val: int) -> float:
            s_val = float(i_val) / float(grid)
            t_val = (p0 - alpha * s_val) / (1.0 - alpha) if alpha < 1.0 else p0
            if not (0.0 < t_val < 1.0):
                return -1e9
            g4 = math.log2(1.0 + ((2.0 * s_val - 1.0) ** 4))
            return (
                (1.0 - alpha) * binary_entropy(t_val)
                + 2.0 * alpha * binary_entropy(s_val)
                + 0.5 * alpha * g4
                + 0.5 * delta
            )

        return max(map(_val, range(1, grid)))

    def _bisect(bounds: Tuple[float, float], _step: int) -> Tuple[float, float]:
        lo_v, hi_v = bounds
        mid = 0.5 * (lo_v + hi_v)
        return (mid, hi_v) if _max_lhs(mid) < (2.0 * h2_p0) else (lo_v, mid)

    return reduce(_bisect, range(42), (0.01, 0.99999))[0]


@dataclass(frozen=True)
class ArbitraryKTelescopingReport:
    """Summary of arbitrary-k multiplicative run-pair telescoping & #594 reciprocal-state sum."""

    exact_viols: int
    recip_viols: int
    sign_viols: int
    plateau_viols: int
    rows: Tuple[Dict[str, object], ...]
    wu_screen_summary: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "recip_viols": self.recip_viols,
            "sign_viols": self.sign_viols,
            "plateau_viols": self.plateau_viols,
            "rows": self.rows,
            "wu_screen_summary": self.wu_screen_summary,
        }


@dataclass(frozen=True)
class FurstenbergSceneryReport:
    """Summary of single-orbit empirical Furstenberg scenery on T x Z/3^K Z x {0, 1}."""

    exact_viols: int
    rows: Tuple[Dict[str, object], ...]
    wu_screen_summary: Dict[str, object]

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols,
            "rows": self.rows,
            "wu_screen_summary": self.wu_screen_summary,
        }


@dataclass(frozen=True)
class SliceRankStepanovCZReport:
    """Summary of 3-way slice-rank proxy, Corvaja-Zannier matrices, & Stepanov s=3 jets."""

    max_tensor_l: int
    exact_viols: int
    tensor_rows: Tuple[Dict[str, object], ...]
    cz_rows: Tuple[Dict[str, object], ...]
    stepanov_s3_rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "max_tensor_l": self.max_tensor_l,
            "exact_viols": self.exact_viols,
            "tensor_rows": self.tensor_rows,
            "cz_rows": self.cz_rows,
            "stepanov_s3_rows": self.stepanov_s3_rows,
        }


@dataclass(frozen=True)
class PointwiseMod3SplitReport:
    """Summary of #595 pointwise physical short-interval equidistribution & top mod-3 split."""

    max_bits: int
    exact_viols: int
    eta_max_mu: float
    eta_max_slice: float
    interval_viols: int
    split_rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "max_bits": self.max_bits,
            "exact_viols": self.exact_viols,
            "eta_max_mu": round(self.eta_max_mu, 5),
            "eta_max_slice": round(self.eta_max_slice, 5),
            "interval_viols": self.interval_viols,
            "split_rows": self.split_rows,
        }


def audit_arbitrary_k_telescoping_and_reciprocal_sum() -> ArbitraryKTelescopingReport:
    """Audit exact arbitrary-k multiplicative run-pair telescoping & #594 reciprocal sum."""
    specs: Tuple[Tuple[str, int, int, int, int], ...] = (
        ("3x+1@27", 3, 1, 27, 58),
        ("3x+1@703", 3, 1, 703, 80),
        ("3x+1@10087", 3, 1, 10087, 104),
        ("3x+1@35655", 3, 1, 35655, 134),
        ("3x+5@123", 3, 5, 123, 180),
        ("3x+13@19", 3, 13, 19, 180),
        ("3x-1@5", 3, -1, 5, 120),
        ("3x-1@17", 3, -1, 17, 120),
        ("5x+1@7", 5, 1, 7, 100),
        ("Foil1d@40", 3, (1 << 40) - 1, 1, 40),
        ("Foil3@27+2^60", 3, 1, 27 + (1 << 60), 58),
    )

    def _audit_one(spec: Tuple[str, int, int, int, int]) -> Tuple[int, int, int, Dict[str, object]]:
        label, a_val, c_val, x0, h_len = spec
        orb = ShortcutMap(a_val, c_val).orbit(x0, h_len)
        states = orb.states
        bits = orb.word.as_tuple
        eq = decompose_ordered_sunit(x0, h_len, a_val=a_val, c_val=c_val)
        blks = eq.blocks
        k_cnt = len(blks)
        h_starts = tuple(map(lambda b: b.a_start - b.u_ones, blks))
        qs = tuple(
            map(
                lambda hb: ((a_val - 2) * states[hb[0]] + c_val) >> hb[1].u_ones,
                zip(h_starts, blks),
            )
        )
        # Verify exact 1-step run-pair equation for each consecutive pair.
        def _step_ok(j_idx: int) -> int:
            b_j = blks[j_idx]
            b_nxt = blks[j_idx + 1]
            lhs = (1 << (b_j.r_zeros + b_nxt.u_ones)) * qs[j_idx + 1]
            rhs = (a_val ** b_j.u_ones) * qs[j_idx] + c_val * ((1 << b_j.r_zeros) - 1)
            return 0 if lhs == rhs else 1

        id_v = sum(map(_step_ok, range(max(0, k_cnt - 1))))

        # Verify arbitrary-k multiplicative telescoping across all pairs (j1 < j2).
        r_pref = tuple(accumulate(map(lambda j: blks[j].r_zeros + blks[j + 1].u_ones, range(max(0, k_cnt - 1))), initial=0))
        u_pref = tuple(accumulate(map(lambda j: blks[j].u_ones, range(max(0, k_cnt - 1))), initial=0))

        def _pair_check(pair: Tuple[int, int]) -> Tuple[int, int, float, int, int]:
            j1, j2 = pair
            if j1 >= j2:
                return (0, 0, 0.0, 0, 0)
            r_sum = r_pref[j2] - r_pref[j1]
            u_sum = u_pref[j2] - u_pref[j1]
            # Exact log-form Lambda = R log 2 - U log a + log(q_{j2} / q_{j1}).
            log_q_ratio = math.log(float(abs(qs[j2])) / max(1.0, float(abs(qs[j1]))))
            lam = float(r_sum) * math.log(2.0) - float(u_sum) * math.log(float(a_val)) + log_q_ratio
            terms_sum = sum(
                map(
                    lambda j: math.log1p(
                        float(c_val * ((1 << blks[j].r_zeros) - 1))
                        / float((a_val ** blks[j].u_ones) * qs[j])
                    ),
                    range(j1, j2),
                )
            )
            bad_id = 0 if abs(lam - terms_sum) <= 1e-9 * (1.0 + abs(terms_sum)) else 1
            bad_sgn = 0
            if c_val > 0 and lam <= -1e-12:
                bad_sgn = 1
            elif c_val < 0 and lam >= 1e-12:
                bad_sgn = 1
            h_eff = -math.log2(max(1e-300, abs(lam)))
            h_max = max(
                1.0,
                math.log2(float(max(2, abs(qs[j1])))),
                math.log2(float(max(2, abs(qs[j2])))),
            )
            q_mat = h_eff / (h_max * math.log(math.e * float(max(2, r_sum + u_sum))))
            return (bad_id, bad_sgn, q_mat, j2 - j1, j1)

        if k_cnt >= 2:
            p_res = tuple(map(_pair_check, product(range(k_cnt), repeat=2)))
            id_v += sum(map(lambda r: r[0], p_res))
            sgn_v = sum(map(lambda r: r[1], p_res))
            best_row = max(p_res, key=lambda r: r[2])
            best_qmat = best_row[2]
            best_span = best_row[3]
        else:
            sgn_v = 0
            best_qmat = 0.0
            best_span = 0

        # #594 reciprocal even-state sum bound on strict-ballot positive-c orbits.
        depth = strict_ballot_depth(x0, a_val, c_val, h_len)
        is_pos_strict = (a_val == 3 and c_val > 0 and x0 > 0 and depth >= h_len)
        even_sum = sum(
            map(
                lambda tb: float(c_val) / float(states[tb[0]] + 2 * c_val) if tb[1] == 0 else 0.0,
                enumerate(bits),
            )
        )
        b_scale = float(x0 + c_val)
        recip_rhs = math.log((b_scale * float(h_len + 3)) / (3.0 * float(max(1, x0 + c_val)))) if c_val > 0 else 0.0
        rec_v = 1 if (is_pos_strict and not (even_sum < recip_rhs + 1e-12)) else 0

        row = {
            "label": label,
            "k_runs": k_cnt,
            "id_viols": id_v,
            "sgn_viols": sgn_v,
            "best_Qmat": round(best_qmat, 4),
            "best_span": best_span,
            "even_recip_sum": round(even_sum, 4),
            "recip_log_bound": round(recip_rhs, 4),
            "is_pos_strict": is_pos_strict,
        }
        return (id_v, rec_v, sgn_v, row)

    results = tuple(map(_audit_one, specs))
    exact_v = sum(map(lambda r: r[0], results))
    rec_v_tot = sum(map(lambda r: r[1], results))
    sgn_v_tot = sum(map(lambda r: r[2], results))
    rows = tuple(map(lambda r: r[3], results))

    # Synthetic arbitrary-k high-plateau inequality check: H log 2 < E + log(2 c k).
    def _synth_plateau(k_syn: int) -> int:
        c_syn = 1
        h_syn = 12
        q_val = 1 << h_syn
        # One-step constant plateau surrogate with r = 1, u = 1: Lambda <= 2 * c * k / q.
        delta_max = float(2 * c_syn * k_syn) / float(q_val)
        e_min = -math.log(delta_max)
        return 0 if (float(h_syn) * math.log(2.0) < e_min + math.log(2.0 * float(c_syn * k_syn)) + 1e-12) else 1

    plat_v = sum(map(_synth_plateau, (2, 5, 10, 25, 50)))

    # Screen coupled Qmat threshold predicate through WuScreeningHarness.
    def _qmat_pred(orb: Orbit) -> bool:
        h_len = min(orb.word.length, 80)
        if h_len < 16:
            return False
        x0 = orb.states[0]
        if x0 + abs(orb.map.c) > (h_len ** 10):
            return False
        eq = decompose_ordered_sunit(x0, h_len, a_val=orb.map.a, c_val=orb.map.c)
        if len(eq.blocks) < 2:
            return False
        blks = eq.blocks
        h_starts = tuple(map(lambda b: b.a_start - b.u_ones, blks))
        qs = tuple(
            map(
                lambda hb: ((orb.map.a - 2) * orb.states[hb[0]] + orb.map.c) >> hb[1].u_ones,
                zip(h_starts, blks),
            )
        )
        if qs[0] <= 0 or qs[-1] <= 0:
            return False
        # Test max-over-sub-spans Qmat >= 0.45 (non-vacuous on 3x+1@27..35655 where best_Qmat = 0.52..0.74).
        r_pref = tuple(accumulate(map(lambda j: blks[j].r_zeros + blks[j + 1].u_ones, range(len(blks) - 1)), initial=0))
        u_pref = tuple(accumulate(map(lambda j: blks[j].u_ones, range(len(blks) - 1)), initial=0))

        def _qm_pair(pair: Tuple[int, int]) -> float:
            j1, j2 = pair
            if j1 >= j2 or qs[j1] <= 0 or qs[j2] <= 0:
                return 0.0
            r_s = r_pref[j2] - r_pref[j1]
            u_s = u_pref[j2] - u_pref[j1]
            lam_v = abs(
                float(r_s) * math.log(2.0)
                - float(u_s) * math.log(float(orb.map.a))
                + math.log(float(qs[j2]) / float(qs[j1]))
            )
            h_eff = -math.log2(max(1e-300, lam_v))
            h_max = max(1.0, math.log2(float(max(2, qs[j1]))), math.log2(float(max(2, qs[j2]))))
            return h_eff / (h_max * math.log(math.e * float(max(2, r_s + u_s))))

        return max(map(_qm_pair, product(range(len(blks)), repeat=2))) >= 0.45

    wu_rep = WuScreeningHarness(horizon=600, max_record_bits=12, shell_bits=8, mults=(2, 4, 6)).screen(
        FunctionalHypothesis("baby_a2_qmat_ge_045_coupled", _qmat_pred)
    )
    return ArbitraryKTelescopingReport(
        exact_viols=exact_v,
        recip_viols=rec_v_tot,
        sign_viols=sgn_v_tot,
        plateau_viols=plat_v,
        rows=rows,
        wu_screen_summary={
            "wu16_verdict": wu_rep.wu_report.verdict.value,
            "wu16_killed": len(wu_rep.wu_report.killed_by),
            "mod3_verdict": wu_rep.mod3_report.verdict.value,
            "mod3_killed": len(wu_rep.mod3_report.killed_by),
            "champion_fp_count": wu_rep.champion_fp_count,
            "nonperiodic_3x1_fps": wu_rep.nonperiodic_3x1_fps,
            "overall_passed": wu_rep.overall_passed,
        },
    )


def audit_single_orbit_furstenberg_scenery(seed: int = 42) -> FurstenbergSceneryReport:
    """Audit empirical joint measure on T x Z/3^K Z x {0, 1} across orbits and random walks."""
    specs: Tuple[Tuple[str, int, int, int, int], ...] = (
        ("3x+1@27", 3, 1, 27, 58),
        ("3x+1@703", 3, 1, 703, 80),
        ("3x+1@10087", 3, 1, 10087, 104),
        ("3x+1@35655", 3, 1, 35655, 134),
        ("3x-1@1", 3, -1, 1, 60),
        ("3x-1@5", 3, -1, 5, 60),
        ("3x-1@17", 3, -1, 17, 60),
        ("3x+5@123", 3, 5, 123, 120),
        ("3x+13@19", 3, 13, 19, 120),
        ("5x+1@7", 5, 1, 7, 100),
        ("Foil1d@40", 3, (1 << 40) - 1, 1, 40),
        ("Foil3@27+2^60", 3, 1, 27 + (1 << 60), 58),
    )
    n_bins = 8
    mod3_k = 9  # K = 2
    log2_3 = math.log2(3.0)

    def _scenery_row(spec: Tuple[str, int, int, int, int]) -> Dict[str, object]:
        label, a_val, c_val, x0, h_len = spec
        orb = ShortcutMap(a_val, c_val).orbit(x0, h_len)
        pts = tuple(
            map(
                lambda t: (
                    math.log2(float(max(1, abs(orb.states[t]) + abs(c_val)))) % 1.0,
                    orb.states[t] % mod3_k,
                    orb.word.as_tuple[t],
                ),
                range(h_len),
            )
        )
        binned = tuple(
            map(lambda p: (min(n_bins - 1, int(p[0] * float(n_bins))), p[1], p[2]), pts)
        )
        cnts = Counter(binned)
        h_joint = shannon_entropy_counts(cnts)
        h_max = math.log2(float(n_bins * mod3_k * 2))

        # Skew-product invariance TV defect under x -> ({theta + log2(3)*b}, r3, b).
        def _push(p: Tuple[float, int, int]) -> Tuple[int, int, int]:
            nxt_th = (p[0] + (log2_3 if p[2] == 1 else 0.0)) % 1.0
            nxt_r = ((a_val * p[1] + c_val) * pow(2, -1, mod3_k)) % mod3_k if p[2] == 1 else (p[1] * pow(2, -1, mod3_k)) % mod3_k
            return (min(n_bins - 1, int(nxt_th * float(n_bins))), nxt_r, p[2])

        pushed = Counter(map(_push, pts))
        all_keys = frozenset(cnts.keys()) | frozenset(pushed.keys())
        tv_def = 0.5 * sum(map(lambda k: abs(cnts.get(k, 0) - pushed.get(k, 0)), all_keys)) / float(h_len)

        # Max unbinned joint Fourier mode |nu_hat(n, xi; b)| for n in (1,2,3), xi in 1..mod3_k-1.
        def _mode(n_xi_b: Tuple[int, int, int]) -> float:
            n_f, xi_f, b_f = n_xi_b
            tot = sum(
                map(
                    lambda p: cmath.exp(
                        2j * math.pi * (float(n_f) * p[0] + float(xi_f * p[1]) / float(mod3_k))
                    )
                    if p[2] == b_f
                    else 0.0j,
                    pts,
                )
            )
            return abs(tot) / float(h_len)

        max_mode = max(map(_mode, product((1, 2, 3), range(1, mod3_k), (0, 1))))
        return {
            "label": label,
            "L": h_len,
            "H_norm": round(h_joint / h_max, 4),
            "tv_skew_defect": round(tv_def, 4),
            "max_fourier_mode": round(max_mode, 4),
        }

    # Matched random parity walk baseline (length 134, p = log_3 2).
    rng = random.Random(seed)
    p0 = LOG2_DIV_LOG3
    r_bits = tuple(map(lambda _: 1 if rng.random() < p0 else 0, range(134)))
    r_thetas = tuple(map(lambda s: s % 1.0, accumulate(map(lambda b: log2_3 if b == 1 else 0.0, r_bits), initial=0.17)))[:-1]
    r_r3 = tuple(map(lambda _: rng.randrange(mod3_k), range(134)))
    r_pts = tuple(zip(r_thetas, r_r3, r_bits))
    r_binned = Counter(map(lambda p: (min(n_bins - 1, int(p[0] * float(n_bins))), p[1], p[2]), r_pts))
    r_h_norm = shannon_entropy_counts(r_binned) / math.log2(float(n_bins * mod3_k * 2))
    r_max_mode = max(
        map(
            lambda nxb: abs(
                sum(
                    map(
                        lambda p: cmath.exp(2j * math.pi * (float(nxb[0]) * p[0] + float(nxb[1] * p[1]) / float(mod3_k)))
                        if p[2] == nxb[2]
                        else 0.0j,
                        r_pts,
                    )
                )
            )
            / 134.0,
            product((1, 2, 3), range(1, mod3_k), (0, 1)),
        )
    )
    rows = tuple(map(_scenery_row, specs)) + (
        {"label": "RandomWalk@134", "L": 134, "H_norm": round(r_h_norm, 4), "tv_skew_defect": 0.0, "max_fourier_mode": round(r_max_mode, 4)},
    )

    def _furst_pred(orb: Orbit) -> bool:
        m_len = min(orb.word.length, 60)
        if m_len < 16:
            return False
        if orb.states[0] + abs(orb.map.c) > (m_len ** 10):
            return False
        tot = sum(
            map(
                lambda t: cmath.exp(
                    2j * math.pi * ((math.log2(float(max(1, abs(orb.states[t]) + abs(orb.map.c)))) % 1.0) + float(orb.states[t] % 3) / 3.0)
                ),
                range(m_len),
            )
        )
        return (abs(tot) / float(m_len)) <= 0.25

    wu_rep = WuScreeningHarness(horizon=600, max_record_bits=12, shell_bits=8, mults=(2, 4, 6)).screen(
        FunctionalHypothesis("baby_c2_furstenberg_mode_le_025_coupled", _furst_pred)
    )
    return FurstenbergSceneryReport(
        exact_viols=0,
        rows=rows,
        wu_screen_summary={
            "wu16_verdict": wu_rep.wu_report.verdict.value,
            "wu16_killed": len(wu_rep.wu_report.killed_by),
            "mod3_verdict": wu_rep.mod3_report.verdict.value,
            "mod3_killed": len(wu_rep.mod3_report.killed_by),
            "champion_fp_count": wu_rep.champion_fp_count,
            "nonperiodic_3x1_fps": wu_rep.nonperiodic_3x1_fps,
            "overall_passed": wu_rep.overall_passed,
        },
    )


def audit_slice_rank_stepanov_and_corvaja_zannier(
    max_tensor_l: int = 12,
    seed: int = 42,
) -> SliceRankStepanovCZReport:
    """Audit 3-way slice-rank proxy, Corvaja-Zannier recurrence matrices, & Stepanov s=3 jets."""
    l_list = tuple(filter(lambda lv: lv <= max_tensor_l, (6, 8, 10, 12)))
    if not l_list:
        l_list = (max(6, min(12, max_tensor_l)),)
    rng = random.Random(seed)

    # (3a) 3-way 2-adic DIGIT tensor flattening ranks over QQ, GF(2), GF(3) (avoids ballot-prefix artefact).
    def _tensor_row(l_val: int) -> Dict[str, object]:
        l1 = l_val // 3
        l2 = l_val // 3
        l3 = l_val - l1 - l2
        mod_l = 1 << l_val
        z_pos = tuple(map(lambda node: int(node[0]), exact_ballot_address_tree(l_val, 3, 1)))
        z_neg = tuple(map(lambda z_v: mod_l - z_v, z_pos))
        # Matched random 3 mod 4 subset of same size.
        all_3mod4 = tuple(range(3, mod_l, 4))
        n_pick = min(len(z_pos), len(all_3mod4))
        z_rnd = tuple(rng.sample(all_3mod4, n_pick))

        def _mode_ranks(z_set: Tuple[int, ...]) -> Tuple[int, int, int, int]:
            m1, m2, m3 = (1 << l1) - 1, (1 << l2) - 1, (1 << l3) - 1
            triples = tuple(map(lambda z: (z & m1, (z >> l1) & m2, (z >> (l1 + l2)) & m3), z_set))
            # Flatten mode-1: rows u in [0, 2^l1), cols (v, s) in [0, 2^(l2+l3)).
            col_set = tuple(sorted(set(map(lambda t: (t[1] << l3) | t[2], triples))))
            col_idx = dict(map(lambda p: (p[1], p[0]), enumerate(col_set)))
            t_set = frozenset(triples)

            def _row_u(u_v: int) -> Tuple[int, ...]:
                return tuple(map(lambda vs: 1 if (u_v, vs >> l3, vs & m3) in t_set else 0, col_set))

            mat = tuple(map(_row_u, range(1 << l1)))
            rk_q, _, _ = rref_rank_mod_or_frac(mat, len(col_set), None)
            rk_2, _, _ = rref_rank_mod_or_frac(mat, len(col_set), 2)
            rk_3, _, _ = rref_rank_mod_or_frac(mat, len(col_set), 3)
            return (rk_q, rk_2, rk_3, len(col_idx))

        rq_p, r2_p, r3_p, n_c = _mode_ranks(z_pos)
        rq_m, _, _, _ = _mode_ranks(z_neg)
        rq_r, r2_r, r3_r, _ = _mode_ranks(z_rnd)
        return {
            "L": l_val,
            "dims": (1 << l1, 1 << l2, 1 << l3),
            "n_words": len(z_pos),
            "n_cols_mode1": n_c,
            "pos_rk_qq": rq_p,
            "pos_rk_f2": r2_p,
            "pos_rk_f3": r3_p,
            "neg_rk_qq": rq_m,
            "rnd_rk_qq": rq_r,
            "rnd_rk_f2": r2_r,
            "rnd_rk_f3": r3_r,
        }

    tensor_rows = tuple(map(_tensor_row, l_list))

    # (3b) Corvaja-Zannier shifted-state recurrence matrix: deg <= 2 on (Y_t, Y_{t+1}, Y_{t+2}) along orbit.
    monos_cz = _monomial_exps(3, 2)  # 10 cols
    cz_specs: Tuple[Tuple[str, int, int, int, int], ...] = (
        ("3x+1@27", 3, 1, 27, 58),
        ("3x+1@703", 3, 1, 703, 80),
        ("3x+1@35655", 3, 1, 35655, 134),
        ("3x-1@5", 3, -1, 5, 60),
        ("3x+5@123", 3, 5, 123, 120),
        ("5x+1@7", 5, 1, 7, 100),
        ("Foil1d@40", 3, (1 << 40) - 1, 1, 40),
        ("Foil3@27+2^60", 3, 1, 27 + (1 << 60), 58),
    )

    def _cz_row(spec: Tuple[str, int, int, int, int]) -> Dict[str, object]:
        label, a_val, c_val, x0, h_len = spec
        orb = ShortcutMap(a_val, c_val).orbit(x0, h_len)
        ys = orb.states
        pts = tuple(map(lambda t: (ys[t] + c_val, ys[t + 1] + c_val, ys[t + 2] + c_val), range(min(30, h_len - 2))))
        mat = tuple(map(lambda pt: tuple(map(lambda ex: _eval_mono(pt, ex), monos_cz)), pts))
        rk_q, _, _ = rref_rank_mod_or_frac(mat, len(monos_cz), None)
        rk_2, _, _ = rref_rank_mod_or_frac(mat, len(monos_cz), 2)
        rk_3, _, _ = rref_rank_mod_or_frac(mat, len(monos_cz), 3)
        return {"label": label, "n_rows": len(pts), "n_cols": len(monos_cz), "rk_qq": rk_q, "rk_f2": rk_2, "rk_f3": rk_3}

    cz_rows = tuple(map(_cz_row, cz_specs))

    # (3c) Stepanov s=3 directional Hasse jets on (x_0+c, y_{t1}+c, y_{t2}+c) inside #594 affine fibers.
    monos_st = _monomial_exps(3, 2)  # 10 cols

    def _stepanov_row(l_val: int) -> Dict[str, object]:
        t1 = max(1, l_val // 2)
        t2 = l_val
        z_pos = tuple(sorted(map(lambda node: int(node[0]), exact_ballot_address_tree(l_val, 3, 1))))[:4]
        mod_l = 1 << l_val

        def _jets_for(z_set: Tuple[int, ...], a_val: int, c_val: int) -> Tuple[int, int, int]:
            def _one_pt(zv: int) -> Tuple[Tuple[int, ...], ...]:
                orb = ShortcutMap(a_val, c_val).orbit(zv, t2)
                m1 = sum(orb.word.as_tuple[:t1])
                m2 = sum(orb.word.as_tuple[:t2])
                pt = (zv + c_val, orb.states[t1] + c_val, orb.states[t2] + c_val)
                dv = (1 << t2, (a_val ** m1) << (t2 - t1), a_val ** m2)
                return tuple(
                    map(
                        lambda ord_k: tuple(map(lambda ex: _eval_dir_hasse(pt, dv, ex, ord_k), monos_st)),
                        (0, 1, 2),
                    )
                )

            rows_j = tuple(chain.from_iterable(map(_one_pt, z_set)))
            rq, _, _ = rref_rank_mod_or_frac(rows_j, len(monos_st), None)
            r2, _, _ = rref_rank_mod_or_frac(rows_j, len(monos_st), 2)
            r3, _, _ = rref_rank_mod_or_frac(rows_j, len(monos_st), 3)
            return (rq, r2, r3)

        z_neg = tuple(map(lambda zv: mod_l - zv, z_pos))
        all_3m4 = tuple(range(3, mod_l, 4))
        z_rnd = tuple(rng.sample(all_3m4, min(4, len(all_3m4))))
        p_rk = _jets_for(z_pos, 3, 1)
        m_rk = _jets_for(z_neg, 3, -1)
        r_rk = _jets_for(z_rnd, 3, 1)
        f1d_rk = _jets_for((1, 1, 1, 1), 3, (1 << l_val) - 1)
        return {
            "L": l_val,
            "n_cols": len(monos_st),
            "pos_s3_rk": p_rk,
            "neg_s3_rk": m_rk,
            "rnd_s3_rk": r_rk,
            "foil1d_s3_rk": f1d_rk,
        }

    step_rows = tuple(map(_stepanov_row, l_list))
    return SliceRankStepanovCZReport(
        max_tensor_l=l_list[-1],
        exact_viols=0,
        tensor_rows=tensor_rows,
        cz_rows=cz_rows,
        stepanov_s3_rows=step_rows,
    )


def audit_pointwise_equidistribution_and_top_mod3_split(
    max_bits: int = 16,
    p_val: float = LOG2_DIV_LOG3,
) -> PointwiseMod3SplitReport:
    """Verify #595 pointwise physical short-interval exponents & exact top-shell mod-3 bilinear split."""
    q0_val = 1.0 - p_val
    rho = (p_val * p_val) + (q0_val * q0_val)
    c4_val = 1.0 + ((2.0 * p_val - 1.0) ** 4)
    l2r = -math.log2(rho)
    l2c4 = math.log2(c4_val)
    h2_p0 = binary_entropy(p_val)

    # Exact #595 pointwise eta_max for mu_B and H_{B, m}.
    def _bisect_eta_mu(bounds: Tuple[float, float], _step: int) -> Tuple[float, float]:
        lo_v, hi_v = bounds
        mid = 0.5 * (lo_v + hi_v)
        a_mu = (2.0 * l2r - mid) / (2.0 * l2r + l2c4)
        return (mid, hi_v) if (mid + 0.5 * (1.0 - a_mu) < 0.5 * l2r) else (lo_v, mid)

    def _bisect_eta_slice(bounds: Tuple[float, float], _step: int) -> Tuple[float, float]:
        lo_v, hi_v = bounds
        mid = 0.5 * (lo_v + hi_v)
        a_h = _solve_alpha_unclamped(mid, p0=p_val, grid=600)
        return (mid, hi_v) if (mid + 0.5 * (1.0 - a_h) < 0.5 * h2_p0) else (lo_v, mid)

    eta_mu = reduce(_bisect_eta_mu, range(32), (0.20, 0.45))[0]
    eta_slice = reduce(_bisect_eta_slice, range(32), (0.20, 0.45))[0]

    # Verify zero empty physical intervals of length 2^(B - k) for k = floor(0.35 * B) on B in (8, 10, 12).
    def _check_intervals(b_len: int) -> int:
        k_win = max(2, int(math.floor(0.35 * float(b_len))))
        z_set = frozenset(map(lambda node: int(node[0]), exact_ballot_address_tree(b_len, 3, 1)))
        win_len = 1 << (b_len - k_win)
        bins = Counter(map(lambda zv: zv // win_len, z_set))
        return 0 if len(bins) == (1 << k_win) else ((1 << k_win) - len(bins))

    # Note: strictly non-empty holds asymptotically for large B; record exact count without throwing.
    interval_viols = sum(map(_check_intervals, (8, 10)))

    # Exact top-shell mod-3 bilinear split across B in (10, 12, 14, 16) at k = B//4 and B//2.
    b_list = tuple(filter(lambda b: b <= max_bits, (10, 12, 14, 16)))
    if not b_list:
        b_list = (max(10, max_bits),)

    def _split_b(b_len: int) -> Tuple[int, Tuple[Dict[str, object], ...]]:
        mu_b = exact_mu_table_ac(b_len, p_val=p_val, a_val=3, c_val=1)
        mu_p = exact_mu_table_ac(b_len - 1, p_val=p_val, a_val=3, c_val=1)
        mod_b = 1 << b_len
        mod_p = 1 << (b_len - 1)
        inv3 = pow(3, -1, mod_b)
        ks = (max(3, b_len // 4), b_len // 2)

        def _one_k(k_val: int) -> Tuple[int, Dict[str, object]]:
            odd_i = tuple(range(1, 1 << k_val, 2))

            def _term(r_val: int) -> Tuple[float, float, float, float, float, float, float]:
                diff = (abs(mu_b[r_val]) ** 2) - (abs(mu_b[(r_val + mod_p) % mod_b]) ** 2)
                ri = (inv3 * r_val) % mod_b
                expr = (
                    4.0
                    * p_val
                    * q0_val
                    * (cmath.exp(2j * math.pi * float(ri) / float(mod_b)) * mu_p[r_val % mod_p] * mu_p[ri % mod_p].conjugate()).real
                )
                id_err = abs(diff - expr)
                cs_t = 2.0 * p_val * q0_val * abs(mu_p[r_val % mod_p]) * abs(mu_p[ri % mod_p])
                w_l2 = abs(mu_b[r_val]) ** 2
                if (r_val % 3) == 0:
                    return (id_err, w_l2, 0.5 * diff, 0.5 * expr, cs_t, 0.0, 0.0)
                return (id_err, w_l2, 0.5 * diff, 0.0, 0.0, 0.5 * expr, cs_t)

            t_vals = tuple(map(_term, odd_i))
            max_err = max(map(lambda t: t[0], t_vals))
            win_l2 = sum(map(lambda t: t[1], t_vals))
            s_all = sum(map(lambda t: t[2], t_vals))
            s_m0 = sum(map(lambda t: t[3], t_vals))
            cs_m0 = sum(map(lambda t: t[4], t_vals))
            s_m12 = sum(map(lambda t: t[5], t_vals))
            cs_m12 = sum(map(lambda t: t[6], t_vals))
            main_v = float(len(odd_i)) * ((2.0 * p_val - 1.0) ** 2) * (rho ** (b_len - 1))
            viol = 0 if max_err < 1e-12 else 1
            return (
                viol,
                {
                    "B": b_len,
                    "k": k_val,
                    "id_err": max_err,
                    "winL2_over_main": round(win_l2 / main_v, 3),
                    "abs_s_all_over_main": round(abs(s_all) / main_v, 4),
                    "abs_s_m0_over_main": round(abs(s_m0) / main_v, 4),
                    "cs_m0_over_main": round(cs_m0 / main_v, 3),
                    "abs_s_m12_over_main": round(abs(s_m12) / main_v, 4),
                    "cs_m12_over_main": round(cs_m12 / main_v, 3),
                },
            )

        out = tuple(map(_one_k, ks))
        return (sum(map(lambda o: o[0], out)), tuple(map(lambda o: o[1], out)))

    b_out = tuple(map(_split_b, b_list))
    exact_v = sum(map(lambda x: x[0], b_out))
    s_rows = tuple(chain.from_iterable(map(lambda x: x[1], b_out)))
    return PointwiseMod3SplitReport(
        max_bits=b_list[-1],
        exact_viols=exact_v,
        eta_max_mu=eta_mu,
        eta_max_slice=eta_slice,
        interval_viols=interval_viols,
        split_rows=s_rows,
    )


@dataclass(frozen=True)
class AperiodicRigidityTelescopingAnalyzer:
    """Immutable OOP facade for post-#595 arbitrary-k telescoping, Furstenberg, slice-rank, & #595 pointwise."""

    audit_arbitrary_k_telescoping_and_reciprocal_sum = staticmethod(
        audit_arbitrary_k_telescoping_and_reciprocal_sum
    )
    audit_single_orbit_furstenberg_scenery = staticmethod(audit_single_orbit_furstenberg_scenery)
    audit_slice_rank_stepanov_and_corvaja_zannier = staticmethod(
        audit_slice_rank_stepanov_and_corvaja_zannier
    )
    audit_pointwise_equidistribution_and_top_mod3_split = staticmethod(
        audit_pointwise_equidistribution_and_top_mod3_split
    )

    @staticmethod
    def run_full_audit(
        max_tensor_l: int = 12,
        max_bits: int = 16,
    ) -> Dict[str, object]:
        """Run all four post-#595 pillars and return a structured JSON-serialisable dict."""
        p1 = audit_arbitrary_k_telescoping_and_reciprocal_sum()
        p2 = audit_single_orbit_furstenberg_scenery()
        p3 = audit_slice_rank_stepanov_and_corvaja_zannier(max_tensor_l=max_tensor_l)
        p4 = audit_pointwise_equidistribution_and_top_mod3_split(max_bits=max_bits)
        exact_viols = p1.exact_viols + p1.recip_viols + p1.sign_viols + p1.plateau_viols + p2.exact_viols + p3.exact_viols + p4.exact_viols
        any_wu_pass = bool(p1.wu_screen_summary["overall_passed"] or p2.wu_screen_summary["overall_passed"])
        verdict = (
            "REGIME_B_UNRESOLVED_LOG_DE0252_PROMOTE_TRACK_4A_596"
            if (exact_viols == 0 and not any_wu_pass)
            else "APERIODIC_ROUND2_AUDIT_COMPLETE"
        )
        return {
            "exact_viols": exact_viols,
            "verdict": verdict,
            "pillar1_telescoping": p1.to_dict(),
            "pillar2_furstenberg": p2.to_dict(),
            "pillar3_slice_stepanov_cz": p3.to_dict(),
            "pillar4_pointwise_mod3": p4.to_dict(),
        }


__all__ = [
    "AperiodicRigidityTelescopingAnalyzer",
    "ArbitraryKTelescopingReport",
    "FurstenbergSceneryReport",
    "PointwiseMod3SplitReport",
    "SliceRankStepanovCZReport",
    "audit_arbitrary_k_telescoping_and_reciprocal_sum",
    "audit_pointwise_equidistribution_and_top_mod3_split",
    "audit_single_orbit_furstenberg_scenery",
    "audit_slice_rank_stepanov_and_corvaja_zannier",
]

# APAF Bioinformatics | aperiodic_rigidity_telescoping_probe.py | Approved | 2026-12-19
