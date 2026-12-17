"""Layer 3: Signed Walsh-Hadamard spectrum and Parseval floor analysis on odd residues."""

from __future__ import annotations

from typing import Dict, List

from .core import VALID_MAPS, ballot_cone_depth, carry_chain_length, popcount, room0_depth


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


def compare_foil_walsh_and_carries(
    bits: int = 12,
    steps: int = 12,
    max_r: int = 6,
) -> Dict[str, object]:
    """Compare Room 0 Walsh spectra and carry chains across 3x+1, 3x-1, and 5x+1 for r = 0..max_r, inf."""
    if bits < 3 or bits > 14:
        raise ValueError("bits should be between 3 and 14 for foil comparison")
    if steps < 1:
        raise ValueError("steps must be >= 1")
    if max_r < 0:
        raise ValueError("max_r must be non-negative")

    n_odd = 1 << (bits - 1)
    lo = (1 << bits) + 1
    odd_inputs = [lo + 2 * idx for idx in range(n_odd)]
    levels: List[int | None] = list(range(0, max_r + 1)) + [None]

    low_max = max(1, bits // 3)
    mid_max = max(low_max + 1, (2 * bits) // 3)
    pop_k = [popcount(k) for k in range(n_odd)]

    by_map: Dict[str, List[Dict[str, object]]] = {}
    mean_full_chains: Dict[str, float] = {}

    for map_name in VALID_MAPS:
        chains = [carry_chain_length(x0, map_name=map_name) for x0 in odd_inputs]
        mean_full = sum(chains) / n_odd
        mean_full_chains[map_name] = round(mean_full, 4)
        rows: List[Dict[str, object]] = []

        for r in levels:
            indicator = [
                1.0 if room0_depth(x0, max_steps=steps, r=r, map_name=map_name) >= steps else 0.0
                for x0 in odd_inputs
            ]
            cone_surv = sum(
                1
                for x0 in odd_inputs
                if ballot_cone_depth(x0, max_steps=steps, r=r, map_name=map_name) >= steps
            )
            coeffs = [val / n_odd for val in fwht(indicator)]
            surv = int(sum(indicator))
            l1_norm = sum(abs(c) for c in coeffs)
            l2_norm = sum(c * c for c in coeffs) ** 0.5
            neg_count = sum(1 for c in coeffs if c < -1e-12)
            low_wt = sum(coeffs[k] for k in range(1, n_odd) if pop_k[k] <= low_max)
            mid_wt = sum(coeffs[k] for k in range(1, n_odd) if low_max < pop_k[k] <= mid_max)
            high_wt = sum(coeffs[k] for k in range(1, n_odd) if pop_k[k] > mid_max)
            eff_chain = (
                mean_full
                if r is None
                else sum(min(c, r) for c in chains) / n_odd
            )

            rows.append(
                {
                    "r": r,
                    "label": "inf" if r is None else str(r),
                    "survivors": surv,
                    "density": round(surv / n_odd, 6),
                    "ballot_cone_survivors": cone_surv,
                    "ballot_cone_density": round(cone_surv / n_odd, 6),
                    "l1_norm": round(l1_norm, 6),
                    "l2_norm": round(l2_norm, 6),
                    "neg_fraction": round(neg_count / n_odd, 4),
                    "low_wt_signed_sum": round(low_wt, 6),
                    "mid_wt_signed_sum": round(mid_wt, 6),
                    "high_wt_signed_sum": round(high_wt, 6),
                    "mean_carry_chain": round(eff_chain, 4),
                }
            )
        by_map[map_name] = rows

    diffs_3p_vs_3m: List[Dict[str, object]] = []
    rows_3p = by_map["3x+1"]
    rows_3m = by_map["3x-1"]
    for rp, rm in zip(rows_3p, rows_3m):
        diffs_3p_vs_3m.append(
            {
                "r": rp["r"],
                "label": rp["label"],
                "delta_survivors": int(rp["survivors"]) - int(rm["survivors"]),
                "delta_l1": round(float(rp["l1_norm"]) - float(rm["l1_norm"]), 6),
                "delta_low_wt_signed": round(
                    float(rp["low_wt_signed_sum"]) - float(rm["low_wt_signed_sum"]), 6
                ),
                "delta_mean_carry_chain": round(
                    float(rp["mean_carry_chain"]) - float(rm["mean_carry_chain"]), 4
                ),
            }
        )

    return {
        "bits": bits,
        "steps": steps,
        "max_r": max_r,
        "room_range": [lo, (1 << (bits + 1)) - 1],
        "n_odd": n_odd,
        "mean_full_carry_chains": mean_full_chains,
        "by_map": by_map,
        "diff_3x_plus_1_vs_3x_minus_1": diffs_3p_vs_3m,
    }
