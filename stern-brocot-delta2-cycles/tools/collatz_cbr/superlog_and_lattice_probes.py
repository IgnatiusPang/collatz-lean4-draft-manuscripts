"""Super-logarithmic horizon extinction, multi-block checkpoint decay, and Wall 2 global LLL lattice probes."""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Dict, List, Sequence, Tuple

from .core import VALID_MAPS, popcount
from .reciprocity import _generate_ballot_words, christoffel_word, cycle_sum_C
from .sign_asymmetric_probes import _all_cyclic_sums

DEFAULT_SUPERLOG_BITS: Tuple[int, ...] = (10, 12, 14, 16)
DEFAULT_SUPERLOG_MULTIPLIERS: Tuple[float, ...] = (1.0, 1.5, 2.0, 3.0, 4.0, 6.0)
DEFAULT_MULTIBLOCK_K: Tuple[int, ...] = (2, 3, 4, 6)
CRITICAL_CHECKPOINT_BETA: float = 100.0 / 201.0


def _log2_exp(count: int, bits: int) -> float | None:
    """Return empirical dyadic exponent log2(count) / bits, or None when count == 0."""
    if count <= 0:
        return None
    return round(math.log2(count) / bits, 6)


def _scan_shell_horizons(
    bits: int,
    map_name: str,
    horizons: Sequence[int],
) -> Dict[int, Dict[str, object]]:
    """Scan all odd inputs in [2^B + 1, 2^(B+1) - 1] up to max(horizons) in one pass."""
    sorted_h = sorted({h for h in horizons if h >= 1})
    if not sorted_h:
        return {}
    max_h = sorted_h[-1]
    horizon_set = set(sorted_h)

    lo = (1 << bits) + 1
    hi = 1 << (bits + 1)
    mult = 5 if map_name == "5x+1" else 3
    is_3p1 = map_name == "3x+1"
    is_3m1 = map_name == "3x-1"

    r0_count = {h: 0 for h in sorted_h}
    cone_count = {h: 0 for h in sorted_h}
    prefix_active_sum = {h: 0 for h in sorted_h}
    tail_active_sum = {h: 0 for h in sorted_h}
    total_active_sum = {h: 0 for h in sorted_h}
    min_active_density: Dict[int, float | None] = {h: None for h in sorted_h}

    for x0 in range(lo, hi, 2):
        cur = x0
        r0_alive = True
        cone_alive = True
        pow2 = 1
        pow_mult = 1
        active_prefix = 0
        active_tail = 0

        for step in range(1, max_h + 1):
            is_odd = (cur & 1) == 1
            if r0_alive and is_odd and (cur & (cur >> 1)) != 0:
                if step <= bits:
                    active_prefix += 1
                else:
                    active_tail += 1

            if cone_alive:
                pow2 <<= 1
                if is_odd:
                    pow_mult *= mult
                if not (pow2 < pow_mult):
                    cone_alive = False

            if r0_alive:
                if not is_odd:
                    nxt = cur >> 1
                elif is_3p1:
                    nxt = (3 * cur + 1) >> 1
                elif is_3m1:
                    nxt = (3 * cur - 1) >> 1
                else:
                    nxt = (5 * cur + 1) >> 1
                if nxt < x0:
                    r0_alive = False
                cur = nxt
            elif cone_alive:
                if not is_odd:
                    cur >>= 1
                elif is_3p1:
                    cur = (3 * cur + 1) >> 1
                elif is_3m1:
                    cur = (3 * cur - 1) >> 1
                else:
                    cur = (5 * cur + 1) >> 1
            else:
                break

            if step in horizon_set:
                if r0_alive:
                    r0_count[step] += 1
                    tot = active_prefix + active_tail
                    prefix_active_sum[step] += active_prefix
                    tail_active_sum[step] += active_tail
                    total_active_sum[step] += tot
                    dens = tot / step
                    prev_min = min_active_density[step]
                    if prev_min is None or dens < prev_min:
                        min_active_density[step] = dens
                if cone_alive:
                    cone_count[step] += 1

            if not r0_alive and not cone_alive:
                break

    out: Dict[int, Dict[str, object]] = {}
    for h in sorted_h:
        rc = r0_count[h]
        cc = cone_count[h]
        pref_steps = min(bits, h)
        tail_steps = max(0, h - bits)
        floor_val = (h - 1) / (3.0 * h) if h >= 1 else 0.0
        obs_min = min_active_density[h]
        out[h] = {
            "horizon": h,
            "room0_survivors": rc,
            "cone_survivors": cc,
            "beta_room0": _log2_exp(rc, bits),
            "beta_cone": _log2_exp(cc, bits),
            "mean_prefix_carry_active_density": (
                round(prefix_active_sum[h] / (rc * pref_steps), 6) if rc > 0 and pref_steps > 0 else None
            ),
            "mean_tail_carry_active_density": (
                round(tail_active_sum[h] / (rc * tail_steps), 6) if rc > 0 and tail_steps > 0 else None
            ),
            "mean_total_carry_active_density": (
                round(total_active_sum[h] / (rc * h), 6) if rc > 0 else None
            ),
            "min_total_carry_active_density": round(obs_min, 6) if obs_min is not None else None,
            "theoretical_3p1_floor": round(floor_val, 6),
            "min_above_3p1_floor": (
                obs_min is None or obs_min + 1e-12 >= floor_val
            ),
        }
    return out


def probe_superlog_horizon_extinction(
    bits_list: Sequence[int] = DEFAULT_SUPERLOG_BITS,
    multipliers: Sequence[float] = DEFAULT_SUPERLOG_MULTIPLIERS,
    maps: Sequence[str] = VALID_MAPS,
) -> Dict[str, object]:
    """Track survivor counts, empirical beta(c), and carry-active density for L = c*B."""
    shells: List[Dict[str, object]] = []
    for bits in bits_list:
        horizons = sorted({max(1, int(round(mult * bits))) for mult in multipliers})
        by_map: Dict[str, List[Dict[str, object]]] = {}
        for map_name in maps:
            scanned = _scan_shell_horizons(bits=bits, map_name=map_name, horizons=horizons)
            rows: List[Dict[str, object]] = []
            for mult in multipliers:
                h = max(1, int(round(mult * bits)))
                row = dict(scanned[h])
                row["multiplier"] = mult
                rows.append(row)
            by_map[map_name] = rows
        shells.append(
            {
                "bits": bits,
                "n_odd": 1 << (bits - 1),
                "by_map": by_map,
            }
        )
    return {
        "bits_list": list(bits_list),
        "multipliers": list(multipliers),
        "critical_beta_threshold": round(CRITICAL_CHECKPOINT_BETA, 6),
        "shells": shells,
    }


def probe_multiblock_checkpoint_decay(
    bits_list: Sequence[int] = DEFAULT_SUPERLOG_BITS,
    k_values: Sequence[int] = DEFAULT_MULTIBLOCK_K,
    maps: Sequence[str] = VALID_MAPS,
) -> Dict[str, object]:
    """Measure checkpoint survivor decay exponents at L = k*B and L = k*(B//2) vs 100/201."""
    shells: List[Dict[str, object]] = []
    for bits in bits_list:
        half_b = max(1, bits // 2)
        horizons = sorted({k * bits for k in k_values} | {k * half_b for k in k_values})
        by_map: Dict[str, List[Dict[str, object]]] = {}
        for map_name in maps:
            scanned = _scan_shell_horizons(bits=bits, map_name=map_name, horizons=horizons)
            rows: List[Dict[str, object]] = []
            for k in k_values:
                full_res = scanned[k * bits]
                half_res = scanned[k * half_b]
                rows.append(
                    {
                        "k": k,
                        "L_full": k * bits,
                        "L_half": k * half_b,
                        "room0_full": full_res["room0_survivors"],
                        "cone_full": full_res["cone_survivors"],
                        "beta_room0_full": full_res["beta_room0"],
                        "beta_cone_full": full_res["beta_cone"],
                        "room0_half": half_res["room0_survivors"],
                        "cone_half": half_res["cone_survivors"],
                        "beta_room0_half": half_res["beta_room0"],
                        "beta_cone_half": half_res["beta_cone"],
                        "full_below_100_201": (
                            full_res["beta_room0"] is None
                            or full_res["beta_room0"] < CRITICAL_CHECKPOINT_BETA
                        ),
                    }
                )
            by_map[map_name] = rows
        shells.append(
            {
                "bits": bits,
                "n_odd": 1 << (bits - 1),
                "by_map": by_map,
            }
        )
    return {
        "bits_list": list(bits_list),
        "k_values": list(k_values),
        "critical_beta_threshold": round(CRITICAL_CHECKPOINT_BETA, 6),
        "shells": shells,
    }


def _dot_frac(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def _gram_schmidt_frac(
    basis: Sequence[Sequence[int]],
) -> Tuple[List[List[Fraction]], List[List[Fraction]], List[Fraction]]:
    """Compute exact rational Gram-Schmidt orthogonalisation for an integer row basis."""
    dim = len(basis)
    cols = len(basis[0])
    b_star: List[List[Fraction]] = []
    mu: List[List[Fraction]] = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
    norm_sq: List[Fraction] = []
    for i in range(dim):
        v = [Fraction(val) for val in basis[i]]
        for j in range(i):
            if norm_sq[j] == 0:
                mu[i][j] = Fraction(0)
            else:
                mu_ij = _dot_frac(v, b_star[j]) / norm_sq[j]
                mu[i][j] = mu_ij
                v = [v[c] - mu_ij * b_star[j][c] for c in range(cols)]
        b_star.append(v)
        norm_sq.append(_dot_frac(v, v))
    return b_star, mu, norm_sq


def lll_reduce(
    basis: Sequence[Sequence[int]],
    delta: Fraction = Fraction(3, 4),
) -> List[List[int]]:
    """Compute exact Fraction-based LLL-reduced basis for integer row vectors."""
    if not basis:
        return []
    b = [list(row) for row in basis]
    n = len(b)
    cols = len(b[0])
    _, mu, norm_sq = _gram_schmidt_frac(b)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            mu_kj = mu[k][j]
            if abs(mu_kj) > Fraction(1, 2):
                q = round(mu_kj)
                if q != 0:
                    b[k] = [b[k][c] - q * b[j][c] for c in range(cols)]
                    _, mu, norm_sq = _gram_schmidt_frac(b)
        lhs = norm_sq[k]
        rhs = (delta - mu[k][k - 1] * mu[k][k - 1]) * norm_sq[k - 1]
        if lhs >= rhs:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            _, mu, norm_sq = _gram_schmidt_frac(b)
            k = max(1, k - 1)
    return b


def _knapsack_lattice_basis(word: Tuple[int, ...], modulus: int) -> Tuple[List[List[int]], int]:
    """Construct Lagarias-Odlyzko (m+1)-dimensional modular knapsack lattice for word mod D."""
    ones_pos = [idx for idx, bit in enumerate(word) if bit == 1]
    m = len(ones_pos)
    scale_w = (math.isqrt(m) + 1) * modulus
    basis: List[List[int]] = []
    for j, pos in enumerate(ones_pos):
        coeff = ((3 ** (m - 1 - j)) * (1 << pos)) % modulus
        row = [0] * (m + 1)
        row[j] = 1
        row[m] = scale_w * coeff
        basis.append(row)
    last_row = [0] * (m + 1)
    last_row[m] = scale_w * modulus
    basis.append(last_row)
    return basis, scale_w


def _analyse_word_lattice(word: Tuple[int, ...], modulus: int) -> Dict[str, object]:
    """Run exact LLL on word's modular knapsack lattice and compare against Gaussian heuristic."""
    m = sum(word)
    dim = m + 1
    basis, scale_w = _knapsack_lattice_basis(word, modulus)
    reduced = lll_reduce(basis)

    norms = [math.sqrt(sum(val * val for val in row)) for row in reduced]
    prod_norms = 1.0
    for nm in norms:
        prod_norms *= nm
    det_val = float(scale_w * modulus)
    orth_defect = prod_norms / det_val if det_val > 0 else 0.0
    gh = math.sqrt(dim / (2.0 * math.pi * math.e)) * (det_val ** (1.0 / dim))

    short_congruence_vecs = [
        row for row in reduced if row[-1] == 0 and any(val != 0 for val in row[:-1])
    ]
    all_ones_hit = any(all(val == 1 for val in row[:-1]) or all(val == -1 for val in row[:-1]) for row in short_congruence_vecs)
    small_ternary_count = sum(1 for row in short_congruence_vecs if all(abs(val) <= 1 for val in row[:-1]))
    min_cong_norm = (
        min(math.sqrt(sum(v * v for v in row[:-1])) for row in short_congruence_vecs)
        if short_congruence_vecs
        else None
    )

    return {
        "m": m,
        "dim": dim,
        "modulus": modulus,
        "v1_norm": round(norms[0], 6),
        "gaussian_heuristic": round(gh, 6),
        "v1_over_gh": round(norms[0] / gh, 6) if gh > 0 else None,
        "orthogonality_defect": round(orth_defect, 6),
        "zero_mod_D_short_vectors": len(short_congruence_vecs),
        "min_zero_mod_D_norm": round(min_cong_norm, 6) if min_cong_norm is not None else None,
        "small_ternary_hits": small_ternary_count,
        "all_ones_cycle_vector_recovered": all_ones_hit,
    }


def _select_sample_words(S: int, m: int, D: int, max_words: int = 3000, n_sample: int = 5) -> List[Tuple[str, Tuple[int, ...]]]:
    """Select Christoffel word plus divisible and coprime strict-ballot sample words."""
    chris = christoffel_word(S, m)
    ballot_words = _generate_ballot_words(S, m, max_words=max_words)
    selected: List[Tuple[str, Tuple[int, ...]]] = [("christoffel", chris)]

    div_words = [w for w in ballot_words if math.gcd(cycle_sum_C(w), D) > 1]
    exact_hits = [w for w in ballot_words if cycle_sum_C(w) % D == 0]
    cop_words = [w for w in ballot_words if math.gcd(cycle_sum_C(w), D) == 1]

    for idx, w in enumerate(exact_hits[:2]):
        selected.append((f"exact_D_{idx}", w))
    for idx, w in enumerate(div_words[: max(1, n_sample // 2)]):
        if w != chris:
            selected.append((f"div_gcd_{idx}", w))
    for idx, w in enumerate(cop_words[: max(1, n_sample - len(div_words[:2]))]):
        if w != chris:
            selected.append((f"coprime_{idx}", w))
    return selected


def _cyclic_shift_lattice_summary(
    word: Tuple[int, ...],
    signed_D: int,
    modulus: int,
) -> Dict[str, object]:
    """Run exact LLL on the (S+1)-dim cyclic-shift lattice C(sigma^t w) mod D."""
    S = len(word)
    dim = S + 1
    shifts = _all_cyclic_sums(word, signed_D)
    scale_w = (math.isqrt(S) + 1) * modulus
    basis: List[List[int]] = []
    for t, val in enumerate(shifts):
        row = [0] * dim
        row[t] = 1
        row[S] = scale_w * (val % modulus)
        basis.append(row)
    last_row = [0] * dim
    last_row[S] = scale_w * modulus
    basis.append(last_row)
    reduced = lll_reduce(basis)
    v1_norm = math.sqrt(sum(v * v for v in reduced[0]))
    return {
        "S": S,
        "dim": dim,
        "v1_norm": round(v1_norm, 6),
        "v1_last_coord": reduced[0][-1],
        "v1_nonzero_entries": sum(1 for v in reduced[0][:-1] if v != 0),
        "v1_preview": reduced[0][: min(8, S)],
    }


def probe_wall2_global_lattice(
    pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13)),
    foil_pairs: Sequence[Tuple[int, int]] = ((11, 7), (19, 12)),
    max_words: int = 3000,
) -> Dict[str, object]:
    """Compare global modular knapsack LLL reduction across 3x+1 and 3x-1 cycle pairs."""
    positive_cases: List[Dict[str, object]] = []
    for S, m in pairs:
        D = (1 << S) - (3 ** m)
        if D <= 0:
            raise ValueError(f"Expected 2^{S} - 3^{m} > 0, got D={D}")
        sample_words = _select_sample_words(S, m, D, max_words=max_words)
        word_reports = []
        for label, w in sample_words:
            rep = _analyse_word_lattice(w, D)
            rep["label"] = label
            rep["C_mod_D"] = cycle_sum_C(w) % D
            rep["gcd_C_D"] = math.gcd(cycle_sum_C(w), D)
            word_reports.append(rep)
        v1_ratios = [r["v1_over_gh"] for r in word_reports if r["v1_over_gh"] is not None]
        cyclic_shift_lll = (
            _cyclic_shift_lattice_summary(christoffel_word(S, m), D, D) if S <= 18 else None
        )
        positive_cases.append(
            {
                "S": S,
                "m": m,
                "D": D,
                "words_analysed": len(word_reports),
                "mean_v1_over_gh": round(sum(v1_ratios) / len(v1_ratios), 6) if v1_ratios else None,
                "any_all_ones_hit": any(r["all_ones_cycle_vector_recovered"] for r in word_reports),
                "total_small_ternary_hits": sum(r["small_ternary_hits"] for r in word_reports),
                "cyclic_shift_lll": cyclic_shift_lll,
                "samples": word_reports,
            }
        )

    foil_cases: List[Dict[str, object]] = []
    for S, m in foil_pairs:
        D_minus = (3 ** m) - (1 << S)
        if D_minus <= 0:
            raise ValueError(f"Expected 3^{m} - 2^{S} > 0 for 3x-1 foil, got {D_minus}")
        sample_words: List[Tuple[str, Tuple[int, ...]]] = [("christoffel", christoffel_word(S, m))]
        if (S, m) == (11, 7):
            sample_words.append(("cycle_x17", (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)))
        else:
            ballot = _generate_ballot_words(S, m, max_words=max_words)
            for idx, w in enumerate(ballot[:4]):
                sample_words.append((f"ballot_{idx}", w))
        word_reports = []
        for label, w in sample_words:
            rep = _analyse_word_lattice(w, D_minus)
            rep["label"] = label
            rep["C_mod_D"] = cycle_sum_C(w) % D_minus
            rep["gcd_C_D"] = math.gcd(cycle_sum_C(w), D_minus)
            word_reports.append(rep)
        v1_ratios = [r["v1_over_gh"] for r in word_reports if r["v1_over_gh"] is not None]
        cyclic_shift_lll = (
            _cyclic_shift_lattice_summary(sample_words[-1][1], -D_minus, D_minus)
            if S <= 18
            else None
        )
        foil_cases.append(
            {
                "S": S,
                "m": m,
                "D_minus": D_minus,
                "words_analysed": len(word_reports),
                "mean_v1_over_gh": round(sum(v1_ratios) / len(v1_ratios), 6) if v1_ratios else None,
                "any_all_ones_hit": any(r["all_ones_cycle_vector_recovered"] for r in word_reports),
                "total_small_ternary_hits": sum(r["small_ternary_hits"] for r in word_reports),
                "cyclic_shift_lll": cyclic_shift_lll,
                "samples": word_reports,
            }
        )

    return {
        "positive_3p1_cases": positive_cases,
        "foil_3m1_cases": foil_cases,
    }


def run_superlog_and_lattice_probes(
    bits_list: Sequence[int] = DEFAULT_SUPERLOG_BITS,
    multipliers: Sequence[float] = DEFAULT_SUPERLOG_MULTIPLIERS,
    k_values: Sequence[int] = DEFAULT_MULTIBLOCK_K,
    lattice_pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13)),
    foil_pairs: Sequence[Tuple[int, int]] = ((11, 7), (19, 12)),
    max_words: int = 3000,
) -> Dict[str, object]:
    """Run Track 1 (superlog-horizon + multiblock-decay) and Track 3 (wall2-lattice) probes."""
    return {
        "superlog_horizon": probe_superlog_horizon_extinction(
            bits_list=bits_list,
            multipliers=multipliers,
        ),
        "multiblock_decay": probe_multiblock_checkpoint_decay(
            bits_list=bits_list,
            k_values=k_values,
        ),
        "wall2_lattice": probe_wall2_global_lattice(
            pairs=lattice_pairs,
            foil_pairs=foil_pairs,
            max_words=max_words,
        ),
    }
