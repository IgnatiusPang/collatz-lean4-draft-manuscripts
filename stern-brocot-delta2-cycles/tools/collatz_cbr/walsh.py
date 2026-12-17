"""Layer 3: Signed Walsh-Hadamard spectrum and Parseval floor analysis on odd residues."""

from __future__ import annotations

from typing import Dict, List

from .core import ballot_cone_depth, popcount


def fwht(vec: List[float]) -> List[float]:
    """Compute the unnormalised in-order Fast Walsh-Hadamard Transform of length 2^k."""
    n = len(vec)
    if n == 0 or (n & (n - 1)) != 0:
        raise ValueError("fwht requires length to be a positive power of 2")
    out = list(vec)
    h = 1
    while h < n:
        step = h * 2
        for i in range(0, n, step):
            for j in range(i, i + h):
                u = out[j]
                v = out[j + h]
                out[j] = u + v
                out[j + h] = u - v
        h = step
    return out


def signed_walsh_spectrum(bits: int, steps: int, r: int | None = None) -> Dict[str, object]:
    """Analyse the signed Walsh spectrum of B-step ballot-cone survival on odd residues mod 2^bits.

    Each index idx in 0..2^(bits-1)-1 represents the odd residue x0 = 2*idx + 1 mod 2^bits.
    """
    if bits < 2 or bits > 15:
        raise ValueError("bits should be between 2 and 15 for interactive Walsh transforms")
    if steps < 1:
        raise ValueError("steps must be >= 1")

    n_odd = 1 << (bits - 1)
    dim_bits = bits - 1

    # f[idx] = 1.0 if x0 = 2*idx + 1 stays inside the strict forward ballot cone for `steps` steps.
    indicator = [
        1.0 if ballot_cone_depth(2 * idx + 1, max_steps=steps, r=r) >= steps else 0.0
        for idx in range(n_odd)
    ]
    raw = fwht(indicator)
    coeffs = [val / n_odd for val in raw]

    survivor_count = int(sum(indicator))
    density = survivor_count / n_odd
    l1_norm = sum(abs(c) for c in coeffs)
    l2_sq = sum(c * c for c in coeffs)
    l2_norm = l2_sq ** 0.5
    signed_sum = sum(coeffs)  # Equals indicator[0] = f(x0 = 1), negative/zero-cancellation at t=0.
    neg_count = sum(1 for c in coeffs if c < -1e-12)
    pos_count = sum(1 for c in coeffs if c > 1e-12)
    zero_count = n_odd - neg_count - pos_count

    weight_bands: List[Dict[str, object]] = []
    cum_signed = 0.0
    cum_l1 = 0.0
    for wt in range(dim_bits + 1):
        band = [coeffs[k] for k in range(n_odd) if popcount(k) == wt]
        band_signed = sum(band)
        band_l1 = sum(abs(c) for c in band)
        cum_signed += band_signed
        cum_l1 += band_l1
        weight_bands.append(
            {
                "wt": wt,
                "mode_count": len(band),
                "band_signed": round(band_signed, 6),
                "band_l1": round(band_l1, 6),
                "cum_signed": round(cum_signed, 6),
                "cum_l1": round(cum_l1, 6),
            }
        )

    return {
        "bits": bits,
        "steps": steps,
        "r": r,
        "r_label": "inf" if r is None else str(r),
        "n_odd": n_odd,
        "survivors": survivor_count,
        "density": round(density, 6),
        "dc_coeff": round(coeffs[0], 6),
        "signed_sum": round(signed_sum, 6),
        "l1_norm": round(l1_norm, 6),
        "l2_norm": round(l2_norm, 6),
        "parseval_mean_f2": round(sum(v * v for v in indicator) / n_odd, 6),
        "pos_modes": pos_count,
        "neg_modes": neg_count,
        "zero_modes": zero_count,
        "neg_fraction": round(neg_count / n_odd, 4),
        "weight_bands": weight_bands,
    }
