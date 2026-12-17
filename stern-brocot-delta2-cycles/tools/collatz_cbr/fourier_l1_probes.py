"""Fourier l1-dimension and sign-asymmetric box probes inspired by Chow-Varju-Yu (arXiv:2402.18395)."""

from __future__ import annotations

import math
from collections import Counter
from typing import Dict, List, Sequence

import numpy as np

from .reciprocity import cycle_sum_C
from .wall1_disjointness_probes import _forward_strict_ballot_words


def _slice_l1_metrics(ind: np.ndarray, L: int) -> Dict[str, object]:
    """Compute DFT l1-norm metrics for a 0/1 indicator vector on Z / 2^L Z."""
    N = int(ind.shape[0])
    card = int(np.sum(ind))
    hat = np.fft.fft(ind)
    abs_hat = np.abs(hat)
    wiener_l1 = float(np.sum(abs_hat) / N)
    s1 = float(np.sum(abs_hat) / card) if card > 0 else 0.0
    gamma1 = math.log2(s1) / L if s1 > 0.0 else 0.0
    entropy_exp = math.log2(card) / L if card > 0 else 0.0
    return {
        "card": card,
        "density": round(card / N, 6),
        "entropy_exp": round(entropy_exp, 6),
        "wiener_l1": round(wiener_l1, 6),
        "S1": round(s1, 6),
        "gamma1": round(gamma1, 6),
        "wiener_l1_over_sqrt_card": round(wiener_l1 / math.sqrt(card), 6) if card > 0 else 0.0,
    }


def probe_ballot_fourier_l1(
    word_lengths: Sequence[int] = (8, 10, 12, 14, 16),
    box_bits_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Measure exact DFT l1 norms of strict ballot-cone preimages C_L cap (-3^m)*[2^B, 2^(B+1))."""
    if max(word_lengths) > 18:
        raise ValueError("Keep word_lengths <= 18 for exact full ballot-word FFTs")

    length_rows: List[Dict[str, object]] = []
    for L in word_lengths:
        N = 1 << L
        mask = N - 1
        words = _forward_strict_ballot_words(L)

        ind_plus = np.zeros(N, dtype=np.float64)
        ind_minus = np.zeros(N, dtype=np.float64)
        m_counts: Counter = Counter()
        z_by_m: Dict[int, List[int]] = {}

        for w in words:
            m = sum(w)
            c_val = cycle_sum_C(w)
            inv3m = pow(pow(3, m, N), -1, N)
            zp = (-c_val * inv3m) & mask
            zm = (-zp) & mask
            ind_plus[zp] = 1.0
            ind_minus[zm] = 1.0
            m_counts[m] += 1
            z_by_m.setdefault(m, []).append(zp)

        peak_m, _ = max(m_counts.items(), key=lambda kv: (kv[1], kv[0]))
        ind_peak = np.zeros(N, dtype=np.float64)
        for zp in z_by_m[peak_m]:
            ind_peak[zp] = 1.0

        hat_plus = np.fft.fft(ind_plus)
        hat_minus = np.fft.fft(ind_minus)
        abs_plus = np.abs(hat_plus)
        abs_minus = np.abs(hat_minus)

        full_metrics = _slice_l1_metrics(ind_plus, L)
        peak_metrics = _slice_l1_metrics(ind_peak, L)
        max_abs_diff = float(np.max(np.abs(abs_plus - abs_minus)))
        card = int(full_metrics["card"])
        wiener_total = float(np.sum(abs_plus))

        xi = np.arange(N, dtype=np.int64)
        freq_dist = np.minimum(xi, N - xi)

        box_rows: List[Dict[str, object]] = []
        for B in box_bits_list:
            if (1 << (B + 2)) > N:
                continue
            lo = 1 << B
            hi = 1 << (B + 1)
            box_len = lo

            ind_box = np.zeros(N, dtype=np.float64)
            ind_box[lo:hi] = 1.0

            centre = 3 * (1 << (B - 1))
            half_w = float(1 << B)
            x_idx = np.arange(N, dtype=np.float64)
            w_fejer = np.maximum(0.0, 2.0 * (1.0 - np.abs(x_idx - centre) / half_w))

            hat_box = np.fft.fft(ind_box)
            hat_fejer = np.fft.fft(w_fejer)

            hits_plus = int(np.sum(ind_plus * ind_box))
            hits_minus = int(np.sum(ind_minus * ind_box))
            main_term = card * box_len / N
            unsigned_l1_err_box = float(np.sum(abs_plus[1:] * np.abs(hat_box[1:])) / N)

            fejer_main = card * float(np.sum(w_fejer)) / N
            unsigned_l1_err_fejer = float(np.sum(abs_plus[1:] * np.abs(hat_fejer[1:])) / N)

            signed_imag_diff_box = float(2.0 * np.sum(np.imag(hat_plus) * np.imag(hat_box)) / N)
            if abs(signed_imag_diff_box - (hits_plus - hits_minus)) >= 1e-6:
                raise AssertionError("Plancherel imaginary-part identity mismatch")

            cutoff = N // box_len
            low_freq_mask = freq_dist <= cutoff
            low_freq_l1_share = float(np.sum(abs_plus[low_freq_mask]) / wiener_total) if wiener_total > 0.0 else 0.0

            box_rows.append(
                {
                    "B": B,
                    "hits_plus": hits_plus,
                    "hits_minus": hits_minus,
                    "main_term": round(main_term, 6),
                    "unsigned_l1_err_box": round(unsigned_l1_err_box, 6),
                    "fejer_main": round(fejer_main, 6),
                    "unsigned_l1_err_fejer": round(unsigned_l1_err_fejer, 6),
                    "fejer_err_log2_over_L": round(math.log2(unsigned_l1_err_fejer) / L, 6)
                    if unsigned_l1_err_fejer > 0.0
                    else 0.0,
                    "signed_imag_diff_box": round(signed_imag_diff_box, 8),
                    "plancherel_diff_err": round(abs(signed_imag_diff_box - (hits_plus - hits_minus)), 10),
                    "low_freq_l1_share": round(low_freq_l1_share, 6),
                }
            )

        length_rows.append(
            {
                "L": L,
                "N": N,
                **full_metrics,
                "max_abs_diff_3x_plus_minus": max_abs_diff,
                "peak_m": int(peak_m),
                "peak_slice": peak_metrics,
                "boxes": box_rows,
            }
        )

    return {
        "word_lengths": list(word_lengths),
        "box_bits_list": list(box_bits_list),
        "entropy_ref_H2_log3_2": round(-(math.log(2, 3) * math.log2(math.log(2, 3)) + (1 - math.log(2, 3)) * math.log2(1 - math.log(2, 3))), 6),
        "rows": length_rows,
    }


def run_fourier_l1_probes(
    word_lengths: Sequence[int] = (8, 10, 12, 14, 16),
    box_bits_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Run the Chow-Varju-Yu inspired Fourier l1-norm probe suite on strict ballot sets."""
    return {
        "ballot_fourier_l1": probe_ballot_fourier_l1(
            word_lengths=word_lengths,
            box_bits_list=box_bits_list,
        )
    }
