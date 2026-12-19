"""Layer 3: Loop-free OOP Signed Walsh-Hadamard spectrum and Parseval floor analyser."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import Dict, List, Optional, Sequence, Tuple

from .core import VALID_MAPS, ballot_cone_depth, carry_chain_length, popcount, room0_depth


def fwht_radix2(vec: Sequence[float]) -> Tuple[float, ...]:
    """Compute unnormalised in-order Fast Walsh-Hadamard Transform of length `2^k` loop-free."""
    n_len = len(vec)
    if n_len == 0 or (n_len & (n_len - 1)) != 0:
        raise ValueError("fwht requires length to be a positive power of 2")
    n_stages = n_len.bit_length() - 1

    def _stage(cur: Tuple[float, ...], stage_idx: int) -> Tuple[float, ...]:
        half = 1 << stage_idx
        step = half << 1

        def _butterfly(base: int) -> Tuple[float, ...]:
            left = cur[base : base + half]
            right = cur[base + half : base + step]
            sums = tuple(map(lambda pair: pair[0] + pair[1], zip(left, right)))
            diffs = tuple(map(lambda pair: pair[0] - pair[1], zip(left, right)))
            return sums + diffs

        return reduce(lambda a, b: a + b, map(_butterfly, range(0, n_len, step)), ())

    return reduce(_stage, range(n_stages), tuple(map(float, vec)))


def fwht(vec: List[float]) -> List[float]:
    """Compute the unnormalised in-order Fast Walsh-Hadamard Transform of length `2^k`."""
    return list(fwht_radix2(vec))


@dataclass(frozen=True)
class WalshSpectrumAnalyzer:
    """Immutable OOP Layer 3 Walsh-Hadamard spectrum analyser for odd residues mod `2^B`."""

    bits: int = 10
    steps: int = 10

    def spectrum(self, r: Optional[int] = None) -> Dict[str, object]:
        """Analyse signed Walsh spectrum of ballot-cone survival on odd residues mod `2^bits`."""
        bits, steps = self.bits, self.steps
        if bits < 2 or bits > 15:
            raise ValueError("bits should be between 2 and 15 for interactive Walsh transforms")
        if steps < 1:
            raise ValueError("steps must be >= 1")

        n_odd = 1 << (bits - 1)
        dim_bits = bits - 1
        indicator = tuple(
            map(
                lambda idx: 1.0 if ballot_cone_depth(2 * idx + 1, max_steps=steps, r=r) >= steps else 0.0,
                range(n_odd),
            )
        )
        coeffs = tuple(map(lambda val: val / n_odd, fwht_radix2(indicator)))
        survivor_count = int(sum(indicator))
        density = survivor_count / n_odd
        l1_norm = sum(map(abs, coeffs))
        l2_sq = sum(map(lambda c: c * c, coeffs))
        l2_norm = l2_sq ** 0.5
        signed_sum = sum(coeffs)
        neg_count = sum(map(lambda c: 1 if c < -1e-12 else 0, coeffs))
        pos_count = sum(map(lambda c: 1 if c > 1e-12 else 0, coeffs))
        zero_count = n_odd - neg_count - pos_count

        def _band_step(
            acc: Tuple[float, float, Tuple[Dict[str, object], ...]],
            wt: int,
        ) -> Tuple[float, float, Tuple[Dict[str, object], ...]]:
            cum_s, cum_l1, rows = acc
            band = tuple(
                map(
                    lambda k: coeffs[k],
                    filter(lambda k: popcount(k) == wt, range(n_odd)),
                )
            )
            band_s = sum(band)
            band_l1 = sum(map(abs, band))
            n_cum_s = cum_s + band_s
            n_cum_l1 = cum_l1 + band_l1
            row: Dict[str, object] = {
                "wt": wt,
                "mode_count": len(band),
                "band_signed": round(band_s, 6),
                "band_l1": round(band_l1, 6),
                "cum_signed": round(n_cum_s, 6),
                "cum_l1": round(n_cum_l1, 6),
            }
            return n_cum_s, n_cum_l1, rows + (row,)

        _, _, bands = reduce(_band_step, range(dim_bits + 1), (0.0, 0.0, ()))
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
            "parseval_mean_f2": round(sum(map(lambda v: v * v, indicator)) / n_odd, 6),
            "pos_modes": pos_count,
            "neg_modes": neg_count,
            "zero_modes": zero_count,
            "neg_fraction": round(neg_count / n_odd, 4),
            "weight_bands": list(bands),
        }

    def compare_foils(self, max_r: int = 6) -> Dict[str, object]:
        """Compare Room 0 Walsh spectra and carry chains across `3x+1`, `3x-1`, and `5x+1`."""
        bits, steps = self.bits, self.steps
        if bits < 3 or bits > 14:
            raise ValueError("bits should be between 3 and 14 for foil comparison")
        if steps < 1:
            raise ValueError("steps must be >= 1")
        if max_r < 0:
            raise ValueError("max_r must be non-negative")

        n_odd = 1 << (bits - 1)
        lo = (1 << bits) + 1
        odd_inputs = tuple(map(lambda idx: lo + 2 * idx, range(n_odd)))
        levels: Tuple[Optional[int], ...] = tuple(range(0, max_r + 1)) + (None,)
        low_max = max(1, bits // 3)
        mid_max = max(low_max + 1, (2 * bits) // 3)
        pop_k = tuple(map(popcount, range(n_odd)))

        def _analyse_map(map_name: str) -> Tuple[str, float, List[Dict[str, object]]]:
            chains = tuple(map(lambda x0: carry_chain_length(x0, map_name=map_name), odd_inputs))
            mean_full = sum(chains) / n_odd

            def _row_for_r(r_val: Optional[int]) -> Dict[str, object]:
                indicator = tuple(
                    map(
                        lambda x0: 1.0 if room0_depth(x0, max_steps=steps, r=r_val, map_name=map_name) >= steps else 0.0,
                        odd_inputs,
                    )
                )
                cone_surv = sum(
                    map(
                        lambda x0: 1 if ballot_cone_depth(x0, max_steps=steps, r=r_val, map_name=map_name) >= steps else 0,
                        odd_inputs,
                    )
                )
                coeffs = tuple(map(lambda val: val / n_odd, fwht_radix2(indicator)))
                surv = int(sum(indicator))
                l1_norm = sum(map(abs, coeffs))
                l2_norm = sum(map(lambda c: c * c, coeffs)) ** 0.5
                neg_count = sum(map(lambda c: 1 if c < -1e-12 else 0, coeffs))
                low_wt = sum(map(lambda k: coeffs[k] if pop_k[k] <= low_max else 0.0, range(1, n_odd)))
                mid_wt = sum(map(lambda k: coeffs[k] if low_max < pop_k[k] <= mid_max else 0.0, range(1, n_odd)))
                high_wt = sum(map(lambda k: coeffs[k] if pop_k[k] > mid_max else 0.0, range(1, n_odd)))
                eff_chain = mean_full if r_val is None else sum(map(lambda c: min(c, r_val), chains)) / n_odd
                return {
                    "r": r_val,
                    "label": "inf" if r_val is None else str(r_val),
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

            return map_name, round(mean_full, 4), list(map(_row_for_r, levels))

        map_results = tuple(map(_analyse_map, VALID_MAPS))
        mean_full_chains = dict(map(lambda item: (item[0], item[1]), map_results))
        by_map = dict(map(lambda item: (item[0], item[2]), map_results))
        diffs_3p_vs_3m = list(
            map(
                lambda pair: {
                    "r": pair[0]["r"],
                    "label": pair[0]["label"],
                    "delta_survivors": int(pair[0]["survivors"]) - int(pair[1]["survivors"]),
                    "delta_l1": round(float(pair[0]["l1_norm"]) - float(pair[1]["l1_norm"]), 6),
                    "delta_low_wt_signed": round(
                        float(pair[0]["low_wt_signed_sum"]) - float(pair[1]["low_wt_signed_sum"]), 6
                    ),
                    "delta_mean_carry_chain": round(
                        float(pair[0]["mean_carry_chain"]) - float(pair[1]["mean_carry_chain"]), 4
                    ),
                },
                zip(by_map["3x+1"], by_map["3x-1"]),
            )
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


def signed_walsh_spectrum(bits: int, steps: int, r: int | None = None) -> Dict[str, object]:
    """Analyse the signed Walsh spectrum of B-step ballot-cone survival on odd residues mod `2^bits`."""
    return WalshSpectrumAnalyzer(bits=bits, steps=steps).spectrum(r=r)


def compare_foil_walsh_and_carries(
    bits: int = 12,
    steps: int = 12,
    max_r: int = 6,
) -> Dict[str, object]:
    """Compare Room 0 Walsh spectra and carry chains across `3x+1`, `3x-1`, and `5x+1`."""
    return WalshSpectrumAnalyzer(bits=bits, steps=steps).compare_foils(max_r=max_r)


# APAF Bioinformatics | walsh.py | Approved | 2026-12-19
