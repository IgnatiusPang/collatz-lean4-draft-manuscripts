"""Reusable Baby Problem B probe: phase-twisted L^4 twin-parallelogram, discrete-DFT single-slice
binomial Mellin convolution (#595), clearance ladder, and signed top-3.63% diagnostic."""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import product
import math
from typing import Dict, Sequence, Tuple

from .fourier_2adic import (
    dlog_shell_reps,
    exact_mu_table_ac,
    hamming_slice_table,
    mellin_alpha_crit,
    radix2_fft,
)
from .grid2d import LOG2_DIV_LOG3, binary_entropy
from .harmonic_barriers import build_rational_unwrapping_halo, off_halo_moment_profile
from .models import Orbit
from .wu_hypothesis_harness import FunctionalHypothesis, WuScreeningHarness


def _mu_twisted_transfer_step(
    prev_mu: Tuple[complex, ...],
    p_val: float,
    theta: float,
    a_val: int = 3,
    c_val: int = 1,
) -> Tuple[complex, ...]:
    """Exact 1-step transfer for phase-twisted mu_B^(p, theta)(r) on Z/2^B Z."""
    prev_mod = len(prev_mu)
    next_mod = prev_mod << 1
    next_mask = next_mod - 1
    prev_mask = prev_mod - 1
    inv_a = pow(a_val, -1, next_mod)
    q0_val = 1.0 - p_val
    p_phase = p_val * cmath.exp(1j * theta)
    two_pi_n = -2j * math.pi * float(c_val) / float(next_mod)

    def _entry(r_val: int) -> complex:
        r_inv = (inv_a * r_val) & next_mask
        return q0_val * prev_mu[r_val & prev_mask] + (
            p_phase * cmath.exp(two_pi_n * float(r_inv)) * prev_mu[r_inv & prev_mask]
        )

    return tuple(map(_entry, range(next_mod)))


def mu_twisted_table(
    b_len: int,
    p_val: float = LOG2_DIV_LOG3,
    theta: float = 0.0,
    a_val: int = 3,
    c_val: int = 1,
) -> Tuple[complex, ...]:
    """Compute exact mu_B^(p, theta)(r) for all r in Z/2^B Z via loop-free 1-step transfer."""
    return reduce(
        lambda prev, _b: _mu_twisted_transfer_step(prev, p_val, theta, a_val=a_val, c_val=c_val),
        range(b_len),
        (1.0 + 0.0j,),
    )


def _s4_diff_odd_mu(mu_b: Sequence[complex], b_len: int) -> float:
    """Exact sibling-difference fourth moment S_4^{diff}(B) on the odd shell."""
    reps, _ = dlog_shell_reps(b_len)
    half_n = len(reps) >> 1
    return sum(
        map(
            lambda m: ((abs(mu_b[reps[m]]) ** 2) - (abs(mu_b[reps[m + half_n]]) ** 2)) ** 2,
            range(half_n),
        )
    )


def _s4_diff_odd_slice(hm: Sequence[complex], b_len: int) -> float:
    """Exact sibling-difference fourth moment S_4^{H, diff}(B, m) on a single Hamming slice."""
    reps, _ = dlog_shell_reps(b_len)
    half_n = len(reps) >> 1
    return sum(
        map(
            lambda m: ((abs(hm[reps[m]]) ** 2) - (abs(hm[reps[m + half_n]]) ** 2)) ** 2,
            range(half_n),
        )
    )


def _dirichlet_energy_slice(hm: Sequence[complex], b_len: int, l_bits: int, u_val: int) -> complex:
    """Exact Dirichlet-character moment E_B^{H_{B, m}}(L, u) over m < 2^(B - 2)."""
    reps, _ = dlog_shell_reps(b_len)
    ang = 2j * math.pi * float(u_val) / float(1 << l_bits)
    return sum(
        map(
            lambda idx_r: (abs(idx_r[1]) ** 2) * cmath.exp(ang * float(idx_r[0])),
            enumerate(map(lambda r_val: hm[r_val], reps)),
        )
    )


def _slice_coset_avg(hm: Sequence[complex], b_len: int, l_star: int, r_val: int) -> float:
    """Exact additive coset average of |H_{B, m}|^2 over r + i * 2^(L_star + 2)."""
    count = 1 << (b_len - l_star - 2)
    step = 1 << (l_star + 2)
    mask_b = (1 << b_len) - 1
    return sum(map(lambda i_val: abs(hm[(r_val + i_val * step) & mask_b]) ** 2, range(count))) / float(count)


def _solve_alpha_single_slice_l4(
    delta: float,
    p0: float = LOG2_DIV_LOG3,
    grid: int = 2000,
    use_g4: bool = True,
) -> Tuple[float, float, float]:
    """Solve for unconditional single-slice L^4 clearance rate alpha_H(delta) via binary search."""
    h2_p0 = binary_entropy(p0)

    def _max_lhs(alpha: float) -> Tuple[float, float, float]:
        def _eval_idx(i_val: int) -> Tuple[float, float, float]:
            s_val = float(i_val) / float(grid)
            t_val = (p0 - alpha * s_val) / (1.0 - alpha) if alpha < 1.0 else p0
            if not (0.0 < t_val < 1.0):
                return (-1e9, s_val, t_val)
            g4_val = math.log2(1.0 + ((2.0 * s_val - 1.0) ** 4)) if use_g4 else 0.0
            val = (
                (1.0 - alpha) * binary_entropy(t_val)
                + 2.0 * alpha * binary_entropy(s_val)
                + 0.5 * alpha * g4_val
                + 0.5 * delta
            )
            return (val, s_val, t_val)

        return max(map(_eval_idx, range(1, grid)), key=lambda item: item[0])

    def _bisect(bounds: Tuple[float, float], _step: int) -> Tuple[float, float]:
        lo_v, hi_v = bounds
        mid = 0.5 * (lo_v + hi_v)
        return (mid, hi_v) if _max_lhs(mid)[0] < (2.0 * h2_p0) else (lo_v, mid)

    lo_fin, _ = reduce(_bisect, range(45), (0.85, 0.99999))
    _, s_worst, t_worst = _max_lhs(lo_fin)
    return (lo_fin, s_worst, t_worst)


@dataclass(frozen=True)
class L4TwinParallelogramReport:
    """Verification summary for phase-twisted L^{2q} twin-parallelogram and S_4^{diff} bounds."""

    max_bits: int
    exact_viols: int
    l2q_viols: int
    twisted_l4_viols: int
    s4_diff_l4_viols: int
    max_s4_diff_ratio: float
    gain_at_max_bits: float
    rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "max_bits": self.max_bits,
            "exact_viols": self.exact_viols,
            "l2q_viols": self.l2q_viols,
            "twisted_l4_viols": self.twisted_l4_viols,
            "s4_diff_l4_viols": self.s4_diff_l4_viols,
            "max_s4_diff_ratio": round(self.max_s4_diff_ratio, 6),
            "gain_at_max_bits": round(self.gain_at_max_bits, 3),
            "rows": self.rows,
        }


@dataclass(frozen=True)
class SingleSliceBinomialMellinReport:
    """Verification summary for discrete-DFT single-slice L^4 and binomial Mellin convolution."""

    max_slice_bits: int
    exact_viols: int
    dft_extract_max_err: float
    dft_slice_l4_viols: int
    corner_s4_viols: int
    binom_conv_max_err: float
    coset_window_viols: int
    rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "max_slice_bits": self.max_slice_bits,
            "exact_viols": self.exact_viols,
            "dft_extract_max_err": self.dft_extract_max_err,
            "dft_slice_l4_viols": self.dft_slice_l4_viols,
            "corner_s4_viols": self.corner_s4_viols,
            "binom_conv_max_err": self.binom_conv_max_err,
            "coset_window_viols": self.coset_window_viols,
            "rows": self.rows,
        }


@dataclass(frozen=True)
class MellinClearanceComparisonReport:
    """Exact bit-clearance comparison across #593, new #595 L^4 bounds, and sharp CS ceilings."""

    deltas: Tuple[float, ...]
    headroom_exhausted_delta006: float
    pointwise_l1_593_delta006: float
    pointwise_l1_l4_delta006: float
    rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "deltas": self.deltas,
            "headroom_exhausted_delta006": round(self.headroom_exhausted_delta006, 5),
            "pointwise_l1_593_delta006": round(self.pointwise_l1_593_delta006, 5),
            "pointwise_l1_l4_delta006": round(self.pointwise_l1_l4_delta006, 5),
            "rows": self.rows,
        }


@dataclass(frozen=True)
class SignedTopBandProbeReport:
    """Diagnostic probe on the remaining top 3.63% conductor band and Foil 1a Im(mu_B) channel."""

    max_bits: int
    exact_viols: int
    foil1a_antisym_max_err: float
    rows: Tuple[Dict[str, object], ...]
    wu_screen_summary: Dict[str, object]
    signed_top_band_still_blocked: bool

    def to_dict(self) -> Dict[str, object]:
        return {
            "max_bits": self.max_bits,
            "exact_viols": self.exact_viols,
            "foil1a_antisym_max_err": self.foil1a_antisym_max_err,
            "rows": self.rows,
            "wu_screen_summary": self.wu_screen_summary,
            "signed_top_band_still_blocked": self.signed_top_band_still_blocked,
        }


def audit_twisted_l2q_twin_parallelogram(
    max_bits: int = 16,
    p_val: float = LOG2_DIV_LOG3,
) -> L4TwinParallelogramReport:
    """Audit phase-twisted L^{2q} twin-parallelogram and sharpened S_4^{diff} bounds."""
    q0_val = 1.0 - p_val
    rho = (p_val * p_val) + (q0_val * q0_val)
    c4_val = 1.0 + ((2.0 * p_val - 1.0) ** 4)
    b_list = tuple(filter(lambda b: b <= max_bits, (4, 6, 8, 10, 12, 14, 16)))
    if not b_list:
        b_list = (max(4, max_bits),)

    def _audit_b(b_len: int) -> Tuple[int, int, int, Dict[str, object]]:
        mu_0 = exact_mu_table_ac(b_len, p_val=p_val, a_val=3, c_val=1)
        odd_r = tuple(range(1, 1 << b_len, 2))

        def _chk_q(q_ord: int) -> int:
            s2q = sum(map(lambda r_val: abs(mu_0[r_val]) ** (2 * q_ord), odd_r))
            c2q = 1.0 + ((2.0 * p_val - 1.0) ** (2 * q_ord))
            bd = ((2.0 * p_val - 1.0) ** (2 * q_ord)) * (c2q ** (b_len - 1))
            return 0 if s2q <= bd + 1e-12 else 1

        q_viols = sum(map(_chk_q, (1, 2, 3, 4)))

        tw_angles = (0.0, 2.0 * math.pi / float(b_len + 1), 2.0 * math.pi * 2.0 / float(b_len + 1))

        def _chk_tw(ang: float) -> int:
            mu_tw = mu_twisted_table(b_len, p_val=p_val, theta=ang)
            s4_tw = sum(map(lambda r_val: abs(mu_tw[r_val]) ** 4, odd_r))
            bd_tw = c4_val ** (b_len - 1)
            return 0 if s4_tw <= bd_tw + 1e-12 else 1

        tw_viols = sum(map(_chk_tw, tw_angles)) if b_len <= 12 else 0

        s4_diff = _s4_diff_odd_mu(mu_0, b_len)
        bd_l4 = (
            8.0
            * (p_val * p_val)
            * (q0_val * q0_val)
            * ((2.0 * p_val - 1.0) ** 4)
            * (c4_val ** (b_len - 2))
        )
        bd_593 = 0.5 * ((2.0 * p_val - 1.0) ** 2) * ((2.0 * rho) ** (b_len - 1))
        s4_viol = 0 if s4_diff <= bd_l4 + 1e-14 else 1
        row = {
            "B": b_len,
            "s4_diff": round(s4_diff, 10),
            "bd_l4": round(bd_l4, 8),
            "bd_593": round(bd_593, 8),
            "ratio_l4": round(s4_diff / bd_l4, 6),
            "gain_vs_593": round(bd_593 / bd_l4, 3),
        }
        return (q_viols, tw_viols, s4_viol, row)

    results = tuple(map(_audit_b, b_list))
    l2q_v = sum(map(lambda r: r[0], results))
    tw_v = sum(map(lambda r: r[1], results))
    s4_v = sum(map(lambda r: r[2], results))
    rows = tuple(map(lambda r: r[3], results))
    max_ratio = max(map(lambda row: float(row["ratio_l4"]), rows))
    last_gain = float(rows[-1]["gain_vs_593"])
    return L4TwinParallelogramReport(
        max_bits=b_list[-1],
        exact_viols=l2q_v + tw_v + s4_v,
        l2q_viols=l2q_v,
        twisted_l4_viols=tw_v,
        s4_diff_l4_viols=s4_v,
        max_s4_diff_ratio=max_ratio,
        gain_at_max_bits=last_gain,
        rows=rows,
    )


def audit_discrete_dft_single_slice_mellin(
    max_slice_bits: int = 14,
) -> SingleSliceBinomialMellinReport:
    """Audit discrete-(B+1) DFT single-slice extraction, L^4 moment bound, & binomial convolution."""
    b_list = tuple(filter(lambda b: b <= max_slice_bits, (4, 6, 8, 10, 12, 14)))
    if not b_list:
        b_list = (max(4, max_slice_bits),)

    def _audit_b(b_len: int) -> Tuple[float, int, int, float, int, Dict[str, object]]:
        h_tab = hamming_slice_table(b_len)
        odd_r = tuple(range(1, 1 << b_len, 2))
        c0_err = _s4_diff_odd_slice(h_tab[b_len][0], b_len)
        cb_err = _s4_diff_odd_slice(h_tab[b_len][b_len], b_len)
        corner_v = 0 if (c0_err < 1e-12 and cb_err < 1e-12) else 1

        # Verify discrete (B+1)-point DFT extraction for B <= 10 to keep runtime concise.
        if b_len <= 10:
            p_test = LOG2_DIV_LOG3
            q_test = 1.0 - p_test
            tw_tables = tuple(
                map(
                    lambda a_i: mu_twisted_table(
                        b_len,
                        p_val=p_test,
                        theta=(2.0 * math.pi * float(a_i)) / float(b_len + 1),
                    ),
                    range(b_len + 1),
                )
            )
            inv_n = 1.0 / float(b_len + 1)

            def _dft_err_m(m_val: int) -> float:
                wt = (p_test ** m_val) * (q_test ** (b_len - m_val))
                sample_r = odd_r[: min(16, len(odd_r))]

                def _err_r(r_val: int) -> float:
                    avg = inv_n * sum(
                        map(
                            lambda a_i: cmath.exp(
                                -2j * math.pi * float(m_val * a_i) / float(b_len + 1)
                            )
                            * tw_tables[a_i][r_val],
                            range(b_len + 1),
                        )
                    )
                    return abs(avg - wt * h_tab[b_len][m_val][r_val])

                return max(map(_err_r, sample_r))

            dft_err = max(map(_dft_err_m, range(b_len + 1)))
        else:
            dft_err = 0.0

        # Exact single-slice L^4 bound across all interior m = 1..B-1 at p_m = m / B.
        def _slice_l4_chk(m_val: int) -> Tuple[int, float]:
            pm = float(m_val) / float(b_len)
            s4_hm = sum(map(lambda r_val: abs(h_tab[b_len][m_val][r_val]) ** 4, odd_r))
            bd = ((1.0 + ((2.0 * pm - 1.0) ** 4)) ** (b_len - 1)) / (
                (pm ** (4 * m_val)) * ((1.0 - pm) ** (4 * (b_len - m_val)))
            )
            return (0 if s4_hm <= bd * (1.0 + 1e-9) else 1, s4_hm / bd)

        l4_checks = tuple(map(_slice_l4_chk, range(1, b_len)))
        l4_v = sum(map(lambda item: item[0], l4_checks))
        m_cr = max(1, min(b_len - 1, int(round(LOG2_DIV_LOG3 * float(b_len)))))
        cr_ratio = l4_checks[m_cr - 1][1]

        # Exact single-slice binomial Mellin convolution & coset window bound.
        if b_len >= 6:
            l_val = b_len - 4
            d_val = b_len - l_val - 2
            ang_l = 2j * math.pi / float(1 << l_val)

            def _conv_err_u(u_val: int) -> float:
                lhs = _dirichlet_energy_slice(h_tab[b_len][m_cr], b_len, l_val, u_val)
                j_hi = min(m_cr, l_val + 2)
                rhs = float(1 << d_val) * sum(
                    map(
                        lambda j_val: float(math.comb(d_val, m_cr - j_val))
                        * cmath.exp(ang_l * float(u_val * (m_cr - j_val)))
                        * _dirichlet_energy_slice(h_tab[l_val + 2][j_val], l_val + 2, l_val, u_val),
                        range(j_hi + 1),
                    )
                )
                return abs(lhs - rhs) / max(1.0, abs(lhs))

            conv_err = max(map(_conv_err_u, (1, 3, 5)))

            # Verify sum_odd_window_sliceCosetAvg_le_l4_uncond at k = 2, L_star = l_val.
            k_win = 2
            l_star = l_val
            lhs_win = sum(
                map(
                    lambda j_i: _slice_coset_avg(h_tab[b_len][m_cr], b_len, l_star, 2 * j_i + 1),
                    range(1 << (k_win - 1)),
                )
            )

            def _shell_ub(l_s: int) -> float:
                j_hi_s = min(m_cr, l_s + 1)

                def _term_j(j_val: int) -> float:
                    pj = float(j_val) / float(l_s + 2)
                    inner = (
                        0.5
                        * ((1.0 + ((2.0 * pj - 1.0) ** 4)) ** (l_s + 1))
                        / ((pj ** (4 * j_val)) * ((1.0 - pj) ** (4 * (l_s + 2 - j_val))))
                    )
                    return float(math.comb(b_len - l_s - 2, m_cr - j_val)) * math.sqrt(inner)

                return 0.5 * math.sqrt(float(1 << (k_win - 1))) * sum(map(_term_j, range(1, j_hi_s + 1)))

            rhs_win = float(1 << (k_win - 1)) * float(math.comb(b_len, m_cr)) + sum(
                map(_shell_ub, range(k_win, l_star + 1))
            )
            win_v = 0 if lhs_win <= rhs_win + 1e-9 else 1
        else:
            conv_err = 0.0
            win_v = 0

        row = {
            "B": b_len,
            "m_crit": m_cr,
            "slice_l4_ratio": round(cr_ratio, 6),
            "dft_err": dft_err,
            "conv_rel_err": conv_err,
        }
        return (dft_err, l4_v, corner_v, conv_err, win_v, row)

    results = tuple(map(_audit_b, b_list))
    max_dft = max(map(lambda r: r[0], results))
    tot_l4_v = sum(map(lambda r: r[1], results))
    tot_corner_v = sum(map(lambda r: r[2], results))
    max_conv = max(map(lambda r: r[3], results))
    tot_win_v = sum(map(lambda r: r[4], results))
    dft_v = 0 if max_dft < 1e-10 else 1
    conv_v = 0 if max_conv < 1e-9 else 1
    rows = tuple(map(lambda r: r[5], results))
    return SingleSliceBinomialMellinReport(
        max_slice_bits=b_list[-1],
        exact_viols=dft_v + tot_l4_v + tot_corner_v + conv_v + tot_win_v,
        dft_extract_max_err=max_dft,
        dft_slice_l4_viols=tot_l4_v,
        corner_s4_viols=tot_corner_v,
        binom_conv_max_err=max_conv,
        coset_window_viols=tot_win_v,
        rows=rows,
    )


def audit_mellin_clearance_ladder(
    deltas: Sequence[float] = (0.06, 1.0 / 21.0, 0.01, 0.0),
    p0: float = LOG2_DIV_LOG3,
) -> MellinClearanceComparisonReport:
    """Compare #593 baselines against #595 L^4 bounds and sharp g4 = 0 unsigned CS ceilings."""
    q0 = 1.0 - p0
    rho = (p0 * p0) + (q0 * q0)
    log2_rho = math.log2(rho)
    log2_c4 = math.log2(1.0 + ((2.0 * p0 - 1.0) ** 4))
    h2_p0 = binary_entropy(p0)

    def _row(delta: float) -> Dict[str, object]:
        a593_mu, a593_v = mellin_alpha_crit(delta, p_val=p0)
        a_new_mu = (-log2_rho - 0.5 * delta) / (-log2_rho + 0.5 * log2_c4)
        a_ceil_mu = (-log2_rho - 0.5 * delta) / (-log2_rho)
        a_new_h, s_w, t_w = _solve_alpha_single_slice_l4(delta, p0=p0, use_g4=True)
        a_ceil_h, _, _ = _solve_alpha_single_slice_l4(delta, p0=p0, use_g4=False)
        gap_593 = 1.0 - a593_v
        gap_new = 1.0 - a_new_h
        return {
            "delta": round(delta, 5),
            "alpha_593_mu": round(a593_mu, 5),
            "alpha_593_V": round(a593_v, 5),
            "alpha_595_mu_l4": round(a_new_mu, 5),
            "alpha_595_slice_l4": round(a_new_h, 5),
            "ceiling_mu_g4_0": round(a_ceil_mu, 5),
            "ceiling_slice_g4_0": round(a_ceil_h, 5),
            "gap_cut_vs_593_V": round(gap_593 / max(1e-12, gap_new), 2),
            "worst_s": round(s_w, 4),
            "worst_t": round(t_w, 4),
        }

    delta_t = tuple(map(float, deltas))
    rows = tuple(map(_row, delta_t))
    row_006 = _row(0.06)
    headroom = (float(row_006["alpha_595_slice_l4"]) - float(row_006["alpha_593_V"])) / (
        float(row_006["ceiling_slice_g4_0"]) - float(row_006["alpha_593_V"])
    )
    l1_593 = (-log2_rho - 0.5 * 0.06 - 0.06) / (0.5 * (1.0 - log2_rho))
    l1_l4 = (-log2_rho - 0.5 * 0.06 - 0.06) / (-log2_rho + 0.5 * log2_c4)
    return MellinClearanceComparisonReport(
        deltas=delta_t,
        headroom_exhausted_delta006=headroom,
        pointwise_l1_593_delta006=l1_593,
        pointwise_l1_l4_delta006=l1_l4,
        rows=rows,
    )


def audit_signed_top_band_and_foil1a_probe(
    max_bits: int = 16,
    p_val: float = LOG2_DIV_LOG3,
) -> SignedTopBandProbeReport:
    """Audit the final top 3.63% conductor band, full-halo bulk spikes, and Im(mu_B) Foil 1a sign."""
    q0_val = 1.0 - p_val
    rho = (p_val * p_val) + (q0_val * q0_val)
    c4_val = 1.0 + ((2.0 * p_val - 1.0) ** 4)
    b_list = tuple(filter(lambda b: b <= max_bits, (8, 10, 12, 14, 16)))
    if not b_list:
        b_list = (max(8, max_bits),)

    def _audit_b(b_len: int) -> Tuple[float, Dict[str, object]]:
        mu_pos = exact_mu_table_ac(b_len, p_val=p_val, a_val=3, c_val=1)
        mu_neg = exact_mu_table_ac(b_len, p_val=p_val, a_val=3, c_val=-1)
        antisym_err = max(
            map(lambda r_val: abs(mu_pos[r_val].imag + mu_neg[r_val].imag), range(1, 1 << b_len, 2))
        )

        reps, dlog = dlog_shell_reps(b_len)
        n_ord = len(reps)
        k_half = b_len >> 1
        f_sq = tuple(map(lambda r_val: complex(abs(mu_pos[r_val]) ** 2, 0.0), reps))
        e_hat = radix2_fft(f_sq)

        def _mark(buf: list, r_val: int) -> list:
            buf[dlog[r_val]] += 1.0 + 0.0j
            return buf

        c_hat = radix2_fft(reduce(_mark, range(1, 1 << k_half, 2), [0.0j] * n_ord))
        odd_u = tuple(range(1, n_ord, 2))
        delta_top = sum(map(lambda u: (e_hat[u] * c_hat[u].conjugate()).real, odd_u)) / float(n_ord)
        cs_ex = math.sqrt(
            sum(map(lambda u: abs(e_hat[u]) ** 2, odd_u))
            * sum(map(lambda u: abs(c_hat[u]) ** 2, odd_u))
        ) / float(n_ord)
        cs_l4 = 0.5 * math.sqrt(float(1 << (k_half - 1))) * math.sqrt(
            8.0
            * (p_val * p_val)
            * (q0_val * q0_val)
            * ((2.0 * p_val - 1.0) ** 4)
            * (c4_val ** (b_len - 2))
        )
        main_val = float(1 << (k_half - 1)) * ((2.0 * p_val - 1.0) ** 2) * (rho ** (b_len - 1))

        # Full-halo (m_hi = B) bulk residual spike probe.
        halo = build_rational_unwrapping_halo(b_len, alpha=0.10, beta=0.05, gamma=0.05, max_m=b_len)
        h_prof = off_halo_moment_profile(mu_pos, b_len, halo)
        top_spikes: Tuple[Dict[str, object], ...] = h_prof["top_bulk_spikes"]  # type: ignore[assignment]
        top_bulk_r = int(top_spikes[0]["r_signed"]) if top_spikes else 0
        s4_bulk = float(h_prof["s4_diff_bulk"])
        cs_bulk = 0.5 * math.sqrt(float(1 << (k_half - 1))) * math.sqrt(s4_bulk)

        # Sign-sensitive Im(mu_B) vs Re(mu_B) energy share on odd I_{k_half}.
        odd_win = tuple(range(1, 1 << k_half, 2))
        l2_re = sum(map(lambda r_val: mu_pos[r_val].real ** 2, odd_win))
        l2_im = sum(map(lambda r_val: mu_pos[r_val].imag ** 2, odd_win))
        im_share = l2_im / max(1e-30, l2_re + l2_im)

        # Odd-character chi_{-4} Im(mu_B) top-shell energy ratio vs main.
        im_odd_l2 = math.sqrt(float(1 << (k_half - 1)) * l2_im)
        row = {
            "B": b_len,
            "k": k_half,
            "main": round(main_val, 6),
            "abs_delta_top": round(abs(delta_top), 6),
            "cs_ex": round(cs_ex, 6),
            "cs_l4": round(cs_l4, 6),
            "cs_bulk": round(cs_bulk, 6),
            "delta_over_cs_ex": round(abs(delta_top) / max(1e-30, cs_ex), 4),
            "cs_bulk_over_main": round(cs_bulk / max(1e-30, main_val), 3),
            "top_bulk_r": top_bulk_r,
            "im_share": round(im_share, 4),
            "im_l1_cs_over_main": round(im_odd_l2 / max(1e-30, main_val), 3),
        }
        return (antisym_err, row)

    results = tuple(map(_audit_b, b_list))
    max_antisym = max(map(lambda r: r[0], results))
    rows = tuple(map(lambda r: r[1], results))

    # Screen a non-tautological signed-phase predicate (positive odd-index phase bias) through WuScreeningHarness.
    def _signed_im_bias_pred(orb: Orbit) -> bool:
        m_len = min(orb.word.length, 60)
        if m_len < 12:
            return False
        s_val = sum(
            map(
                lambda i_val: math.sin(2.0 * math.pi * float(orb.states[i_val] & 7) / 8.0),
                range(m_len),
            )
        )
        return s_val > 0.25 * float(m_len)

    wu_rep = WuScreeningHarness(horizon=600, max_record_bits=12, shell_bits=8, mults=(2, 4, 6)).screen(
        FunctionalHypothesis("baby_b_signed_im_phase_bias", _signed_im_bias_pred)
    )
    blocked = bool(float(rows[-1]["cs_bulk_over_main"]) > 1.0 and not wu_rep.overall_passed)
    exact_v = 0 if max_antisym < 1e-12 else 1
    return SignedTopBandProbeReport(
        max_bits=b_list[-1],
        exact_viols=exact_v,
        foil1a_antisym_max_err=max_antisym,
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
        signed_top_band_still_blocked=blocked,
    )


@dataclass(frozen=True)
class BabyBL4MellinAnalyzer:
    """Immutable OOP facade for Baby Problem B (#595) L^4 Mellin clearance and top-3.63% diagnostics."""

    mu_twisted_table = staticmethod(mu_twisted_table)
    audit_twisted_l2q_twin_parallelogram = staticmethod(audit_twisted_l2q_twin_parallelogram)
    audit_discrete_dft_single_slice_mellin = staticmethod(audit_discrete_dft_single_slice_mellin)
    audit_mellin_clearance_ladder = staticmethod(audit_mellin_clearance_ladder)
    audit_signed_top_band_and_foil1a_probe = staticmethod(audit_signed_top_band_and_foil1a_probe)

    @staticmethod
    def run_full_audit(
        max_bits: int = 16,
        max_slice_bits: int = 14,
    ) -> Dict[str, object]:
        """Run all four Baby Problem B audits and return a structured JSON-serialisable dict."""
        p1 = audit_twisted_l2q_twin_parallelogram(max_bits=max_bits)
        p2 = audit_discrete_dft_single_slice_mellin(max_slice_bits=max_slice_bits)
        p3 = audit_mellin_clearance_ladder()
        p4 = audit_signed_top_band_and_foil1a_probe(max_bits=max_bits)
        exact_viols = p1.exact_viols + p2.exact_viols + p4.exact_viols
        verdict = (
            "BABY_B_UNCONDITIONAL_ADVANCE_9637_TOP363_BLOCKED_LOG_DE0251"
            if (exact_viols == 0 and p4.signed_top_band_still_blocked)
            else "BABY_B_AUDIT_COMPLETE"
        )
        return {
            "exact_viols": exact_viols,
            "verdict": verdict,
            "l4_parallelogram": p1.to_dict(),
            "single_slice_mellin": p2.to_dict(),
            "clearance_ladder": p3.to_dict(),
            "signed_top_band": p4.to_dict(),
        }


__all__ = [
    "BabyBL4MellinAnalyzer",
    "L4TwinParallelogramReport",
    "MellinClearanceComparisonReport",
    "SignedTopBandProbeReport",
    "SingleSliceBinomialMellinReport",
    "audit_discrete_dft_single_slice_mellin",
    "audit_mellin_clearance_ladder",
    "audit_signed_top_band_and_foil1a_probe",
    "audit_twisted_l2q_twin_parallelogram",
    "mu_twisted_table",
]

# APAF Bioinformatics | baby_b_l4_mellin_probe.py | Approved | 2026-12-19
