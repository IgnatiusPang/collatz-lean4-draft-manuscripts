"""Loop-free OOP super-logarithmic horizon extinction, checkpoint decay, & Wall 2 LLL lattice probes."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import accumulate, islice
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .core import VALID_MAPS
from .reciprocity import christoffel_word, cycle_sum_C, generate_ballot_words
from .sign_asymmetric_probes import all_cyclic_sums

DEFAULT_SUPERLOG_BITS: Tuple[int, ...] = (10, 12, 14, 16)
DEFAULT_SUPERLOG_MULTIPLIERS: Tuple[float, ...] = (1.0, 1.5, 2.0, 3.0, 4.0, 6.0)
DEFAULT_MULTIBLOCK_K: Tuple[int, ...] = (2, 3, 4, 6)
CRITICAL_CHECKPOINT_BETA: float = 100.0 / 201.0


def _log2_exp(count: int, bits: int) -> Optional[float]:
    return round(math.log2(count) / bits, 6) if count > 0 else None


def _dot_frac(u_vec: Sequence[Fraction], v_vec: Sequence[Fraction]) -> Fraction:
    return sum(map(lambda pair: pair[0] * pair[1], zip(u_vec, v_vec)), Fraction(0))


def _gram_schmidt_frac(
    basis: Sequence[Sequence[int]],
) -> Tuple[List[List[Fraction]], List[List[Fraction]], List[Fraction]]:
    dim = len(basis)
    cols = len(basis[0])

    def _add_row(acc: Tuple[List[List[Fraction]], List[List[Fraction]], List[Fraction]], i_idx: int):
        b_star, mu, norm_sq = acc
        v_init = tuple(map(Fraction, basis[i_idx]))
        mu_row = [Fraction(0)] * dim

        def _proj(v_cur: Tuple[Fraction, ...], j_idx: int) -> Tuple[Fraction, ...]:
            if norm_sq[j_idx] == 0:
                return v_cur
            mu_ij = _dot_frac(v_cur, b_star[j_idx]) / norm_sq[j_idx]
            mu_row[j_idx] = mu_ij
            bj = b_star[j_idx]
            return tuple(map(lambda c: v_cur[c] - mu_ij * bj[c], range(cols)))

        v_final = reduce(_proj, range(i_idx), v_init)
        v_list = list(v_final)
        return b_star + [v_list], mu + [mu_row], norm_sq + [_dot_frac(v_final, v_final)]

    return reduce(_add_row, range(dim), ([], [], []))


def lll_reduce(
    basis: Sequence[Sequence[int]],
    delta: Fraction = Fraction(3, 4),
) -> List[List[int]]:
    """Compute exact `Fraction`-based LLL-reduced basis for integer row vectors loop-free."""
    if not basis:
        return []
    b_init = tuple(map(tuple, basis))
    n_dim = len(b_init)
    cols = len(b_init[0])
    if n_dim <= 1:
        return list(map(list, b_init))
    _, mu0, ns0 = _gram_schmidt_frac(b_init)
    half = Fraction(1, 2)
    step_cap = max(500, n_dim * n_dim * 250)

    def _lll_step(state, _iter_idx: int):
        b_cur, mu_cur, ns_cur, k_idx, done = state
        if done or k_idx >= n_dim:
            return b_cur, mu_cur, ns_cur, k_idx, True

        def _size_reduce(sr_acc, j_idx: int):
            br, mur, nsr = sr_acc
            mu_kj = mur[k_idx][j_idx]
            if abs(mu_kj) <= half:
                return sr_acc
            q_val = round(mu_kj)
            if q_val == 0:
                return sr_acc
            row_k = br[k_idx]
            row_j = br[j_idx]
            new_row = tuple(map(lambda c: row_k[c] - q_val * row_j[c], range(cols)))
            new_b = br[:k_idx] + (new_row,) + br[k_idx + 1 :]
            _, new_mu, new_ns = _gram_schmidt_frac(new_b)
            return new_b, new_mu, new_ns

        b_sr, mu_sr, ns_sr = reduce(_size_reduce, range(k_idx - 1, -1, -1), (b_cur, mu_cur, ns_cur))
        lhs = ns_sr[k_idx]
        rhs = (delta - mu_sr[k_idx][k_idx - 1] * mu_sr[k_idx][k_idx - 1]) * ns_sr[k_idx - 1]
        if lhs >= rhs:
            n_k = k_idx + 1
            return b_sr, mu_sr, ns_sr, n_k, n_k >= n_dim
        swapped = (
            b_sr[: k_idx - 1]
            + (b_sr[k_idx], b_sr[k_idx - 1])
            + b_sr[k_idx + 1 :]
        )
        _, sw_mu, sw_ns = _gram_schmidt_frac(swapped)
        return swapped, sw_mu, sw_ns, max(1, k_idx - 1), False

    init_st = (b_init, mu0, ns0, 1, False)
    stream = islice(accumulate(range(step_cap), _lll_step, initial=init_st), 1, None)
    hit = next(filter(lambda st: st[4], stream), None)
    if hit is None:
        hit = reduce(lambda st, i: st if st[4] else _lll_step(st, i), range(step_cap), init_st)
    return list(map(list, hit[0]))


def _scan_shell_horizons(
    bits: int,
    map_name: str,
    horizons: Sequence[int],
) -> Dict[int, Dict[str, object]]:
    sorted_h = sorted(frozenset(filter(lambda h: h >= 1, horizons)))
    if not sorted_h:
        return {}
    max_h = sorted_h[-1]
    horizon_set = frozenset(sorted_h)
    lo, hi = (1 << bits) + 1, 1 << (bits + 1)
    mult = 5 if map_name == "5x+1" else 3
    is_3p1 = map_name == "3x+1"
    is_3m1 = map_name == "3x-1"

    r0_count = dict(map(lambda h: (h, 0), sorted_h))
    cone_count = dict(map(lambda h: (h, 0), sorted_h))
    pref_act_sum = dict(map(lambda h: (h, 0), sorted_h))
    tail_act_sum = dict(map(lambda h: (h, 0), sorted_h))
    tot_act_sum = dict(map(lambda h: (h, 0), sorted_h))
    min_act_dens: Dict[int, Optional[float]] = dict(map(lambda h: (h, None), sorted_h))

    def _trace_x0(x0: int) -> None:
        def _adv(st: Tuple[int, bool, bool, int, int, int, int], step: int):
            cur, r0_ok, cone_ok, p2, pm, a_pref, a_tail = st
            if not r0_ok and not cone_ok:
                return st
            is_odd = (cur & 1) == 1
            n_pref, n_tail = a_pref, a_tail
            if r0_ok and is_odd and (cur & (cur >> 1)) != 0:
                if step <= bits:
                    n_pref += 1
                else:
                    n_tail += 1
            n_p2, n_pm, n_cone = p2, pm, cone_ok
            if cone_ok:
                n_p2 = p2 << 1
                n_pm = pm * mult if is_odd else pm
                n_cone = n_p2 < n_pm
            if not is_odd:
                nxt = cur >> 1
            elif is_3p1:
                nxt = (3 * cur + 1) >> 1
            elif is_3m1:
                nxt = (3 * cur - 1) >> 1
            else:
                nxt = (5 * cur + 1) >> 1
            n_r0 = r0_ok and (nxt >= x0)
            if step in horizon_set:
                if n_r0:
                    r0_count[step] += 1
                    tot = n_pref + n_tail
                    pref_act_sum[step] += n_pref
                    tail_act_sum[step] += n_tail
                    tot_act_sum[step] += tot
                    dens = tot / step
                    prev = min_act_dens[step]
                    if prev is None or dens < prev:
                        min_act_dens[step] = dens
                if n_cone:
                    cone_count[step] += 1
            return nxt, n_r0, n_cone, n_p2, n_pm, n_pref, n_tail

        _ = reduce(_adv, range(1, max_h + 1), (x0, True, True, 1, 1, 0, 0))

    _ = tuple(map(_trace_x0, range(lo, hi, 2)))

    def _entry(h_val: int) -> Tuple[int, Dict[str, object]]:
        rc = r0_count[h_val]
        cc = cone_count[h_val]
        pref_steps = min(bits, h_val)
        tail_steps = max(0, h_val - bits)
        floor_val = (h_val - 1) / (3.0 * h_val) if h_val >= 1 else 0.0
        obs_min = min_act_dens[h_val]
        return h_val, {
            "horizon": h_val,
            "room0_survivors": rc,
            "cone_survivors": cc,
            "beta_room0": _log2_exp(rc, bits),
            "beta_cone": _log2_exp(cc, bits),
            "mean_prefix_carry_active_density": round(pref_act_sum[h_val] / (rc * pref_steps), 6) if rc > 0 and pref_steps > 0 else None,
            "mean_tail_carry_active_density": round(tail_act_sum[h_val] / (rc * tail_steps), 6) if rc > 0 and tail_steps > 0 else None,
            "mean_total_carry_active_density": round(tot_act_sum[h_val] / (rc * h_val), 6) if rc > 0 else None,
            "min_total_carry_active_density": round(obs_min, 6) if obs_min is not None else None,
            "theoretical_3p1_floor": round(floor_val, 6),
            "min_above_3p1_floor": obs_min is None or obs_min + 1e-12 >= floor_val,
        }

    return dict(map(_entry, sorted_h))


def _row_norm(row: Sequence[int]) -> float:
    return math.sqrt(sum(map(lambda v: v * v, row)))


def _knapsack_lattice_basis(word: Tuple[int, ...], modulus: int) -> Tuple[List[List[int]], int]:
    ones_pos = tuple(filter(lambda idx: word[idx] == 1, range(len(word))))
    m_val = len(ones_pos)
    scale_w = (math.isqrt(m_val) + 1) * modulus

    def _row(item: Tuple[int, int]) -> List[int]:
        j_idx, pos = item
        coeff = ((3 ** (m_val - 1 - j_idx)) * (1 << pos)) % modulus
        return [1 if c == j_idx else (scale_w * coeff if c == m_val else 0) for c in range(m_val + 1)]

    last_row = [scale_w * modulus if c == m_val else 0 for c in range(m_val + 1)]
    return list(map(_row, enumerate(ones_pos))) + [last_row], scale_w


def _analyse_word_lattice(word: Tuple[int, ...], modulus: int) -> Dict[str, object]:
    m_val = sum(word)
    dim = m_val + 1
    basis, scale_w = _knapsack_lattice_basis(word, modulus)
    reduced = lll_reduce(basis)
    norms = tuple(map(_row_norm, reduced))
    prod_norms = reduce(lambda a, b: a * b, norms, 1.0)
    det_val = float(scale_w * modulus)
    orth_defect = prod_norms / det_val if det_val > 0 else 0.0
    gh_val = math.sqrt(dim / (2.0 * math.pi * math.e)) * (det_val ** (1.0 / dim))
    short_cong = tuple(filter(lambda row: row[-1] == 0 and any(map(lambda v: v != 0, row[:-1])), reduced))
    all_ones_hit = any(
        map(lambda row: all(map(lambda v: v == 1, row[:-1])) or all(map(lambda v: v == -1, row[:-1])), short_cong)
    )
    small_ternary = sum(map(lambda row: 1 if all(map(lambda v: abs(v) <= 1, row[:-1])) else 0, short_cong))
    min_cong = min(map(lambda row: _row_norm(row[:-1]), short_cong)) if short_cong else None
    return {
        "m": m_val,
        "dim": dim,
        "modulus": modulus,
        "v1_norm": round(norms[0], 6),
        "gaussian_heuristic": round(gh_val, 6),
        "v1_over_gh": round(norms[0] / gh_val, 6) if gh_val > 0 else None,
        "orthogonality_defect": round(orth_defect, 6),
        "zero_mod_D_short_vectors": len(short_cong),
        "min_zero_mod_D_norm": round(min_cong, 6) if min_cong is not None else None,
        "small_ternary_hits": small_ternary,
        "all_ones_cycle_vector_recovered": all_ones_hit,
    }


def _select_sample_words(
    s_len: int,
    m_val: int,
    d_val: int,
    max_words: int = 3000,
    n_sample: int = 5,
) -> List[Tuple[str, Tuple[int, ...]]]:
    chris = christoffel_word(s_len, m_val)
    ballot_words = generate_ballot_words(s_len, m_val, max_words=max_words)
    div_words = tuple(filter(lambda w: math.gcd(cycle_sum_C(w), d_val) > 1, ballot_words))
    exact_hits = tuple(filter(lambda w: cycle_sum_C(w) % d_val == 0, ballot_words))
    cop_words = tuple(filter(lambda w: math.gcd(cycle_sum_C(w), d_val) == 1, ballot_words))
    exact_sel = tuple(map(lambda iw: (f"exact_D_{iw[0]}", iw[1]), enumerate(exact_hits[:2])))
    div_sel = tuple(map(lambda iw: (f"div_gcd_{iw[0]}", iw[1]), filter(lambda iw: iw[1] != chris, enumerate(div_words[: max(1, n_sample // 2)]))))
    cop_sel = tuple(map(lambda iw: (f"coprime_{iw[0]}", iw[1]), filter(lambda iw: iw[1] != chris, enumerate(cop_words[: max(1, n_sample - len(div_words[:2]))]))))
    return [("christoffel", chris)] + list(exact_sel) + list(div_sel) + list(cop_sel)


def _cyclic_shift_lattice_summary(word: Tuple[int, ...], signed_d: int, modulus: int) -> Dict[str, object]:
    s_len = len(word)
    dim = s_len + 1
    shifts = all_cyclic_sums(word, signed_d)
    scale_w = (math.isqrt(s_len) + 1) * modulus

    def _row(tv: Tuple[int, int]) -> List[int]:
        t_idx, val = tv
        return [1 if c == t_idx else (scale_w * (val % modulus) if c == s_len else 0) for c in range(dim)]

    last_row = [scale_w * modulus if c == s_len else 0 for c in range(dim)]
    reduced = lll_reduce(list(map(_row, enumerate(shifts))) + [last_row])
    return {
        "S": s_len,
        "dim": dim,
        "v1_norm": round(_row_norm(reduced[0]), 6),
        "v1_last_coord": reduced[0][-1],
        "v1_nonzero_entries": sum(map(lambda v: 1 if v != 0 else 0, reduced[0][:-1])),
        "v1_preview": reduced[0][: min(8, s_len)],
    }


@dataclass(frozen=True)
class SuperlogLatticeLegacySuite:
    """Immutable OOP suite unifying super-log extinction, checkpoint decay, & Wall 2 LLL probes."""

    def run_superlog_horizon_extinction(
        self,
        bits_list: Sequence[int] = DEFAULT_SUPERLOG_BITS,
        multipliers: Sequence[float] = DEFAULT_SUPERLOG_MULTIPLIERS,
        maps: Sequence[str] = VALID_MAPS,
    ) -> Dict[str, object]:
        def _shell(bits: int) -> Dict[str, object]:
            horizons = sorted(frozenset(map(lambda mult: max(1, int(round(mult * bits))), multipliers)))

            def _map_entry(map_name: str) -> Tuple[str, List[Dict[str, object]]]:
                scanned = _scan_shell_horizons(bits=bits, map_name=map_name, horizons=horizons)
                rows = list(map(lambda m: dict(scanned[max(1, int(round(m * bits)))], multiplier=m), multipliers))
                return map_name, rows

            return {"bits": bits, "n_odd": 1 << (bits - 1), "by_map": dict(map(_map_entry, maps))}

        return {
            "bits_list": list(bits_list),
            "multipliers": list(multipliers),
            "critical_beta_threshold": round(CRITICAL_CHECKPOINT_BETA, 6),
            "shells": list(map(_shell, bits_list)),
        }

    def run_multiblock_checkpoint_decay(
        self,
        bits_list: Sequence[int] = DEFAULT_SUPERLOG_BITS,
        k_values: Sequence[int] = DEFAULT_MULTIBLOCK_K,
        maps: Sequence[str] = VALID_MAPS,
    ) -> Dict[str, object]:
        def _shell(bits: int) -> Dict[str, object]:
            half_b = max(1, bits // 2)
            horizons = sorted(frozenset(map(lambda k: k * bits, k_values)) | frozenset(map(lambda k: k * half_b, k_values)))

            def _map_entry(map_name: str) -> Tuple[str, List[Dict[str, object]]]:
                scanned = _scan_shell_horizons(bits=bits, map_name=map_name, horizons=horizons)

                def _k_row(k_val: int) -> Dict[str, object]:
                    full_res = scanned[k_val * bits]
                    half_res = scanned[k_val * half_b]
                    return {
                        "k": k_val,
                        "L_full": k_val * bits,
                        "L_half": k_val * half_b,
                        "room0_full": full_res["room0_survivors"],
                        "cone_full": full_res["cone_survivors"],
                        "beta_room0_full": full_res["beta_room0"],
                        "beta_cone_full": full_res["beta_cone"],
                        "room0_half": half_res["room0_survivors"],
                        "cone_half": half_res["cone_survivors"],
                        "beta_room0_half": half_res["beta_room0"],
                        "beta_cone_half": half_res["beta_cone"],
                        "full_below_100_201": full_res["beta_room0"] is None or full_res["beta_room0"] < CRITICAL_CHECKPOINT_BETA,
                    }

                return map_name, list(map(_k_row, k_values))

            return {"bits": bits, "n_odd": 1 << (bits - 1), "by_map": dict(map(_map_entry, maps))}

        return {
            "bits_list": list(bits_list),
            "k_values": list(k_values),
            "critical_beta_threshold": round(CRITICAL_CHECKPOINT_BETA, 6),
            "shells": list(map(_shell, bits_list)),
        }

    def run_wall2_global_lattice(
        self,
        pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13)),
        foil_pairs: Sequence[Tuple[int, int]] = ((11, 7), (19, 12)),
        max_words: int = 3000,
    ) -> Dict[str, object]:
        def _rep_for(modulus: int, lw: Tuple[str, Tuple[int, ...]]) -> Dict[str, object]:
            label, word = lw
            rep = _analyse_word_lattice(word, modulus)
            rep["label"] = label
            rep["C_mod_D"] = cycle_sum_C(word) % modulus
            rep["gcd_C_D"] = math.gcd(cycle_sum_C(word), modulus)
            return rep

        def _pos_case(sm: Tuple[int, int]) -> Dict[str, object]:
            s_len, m_val = sm
            d_val = (1 << s_len) - (3 ** m_val)
            if d_val <= 0:
                raise ValueError(f"Expected 2^{s_len} - 3^{m_val} > 0, got D={d_val}")
            samples = _select_sample_words(s_len, m_val, d_val, max_words=max_words)
            reports = list(map(lambda lw: _rep_for(d_val, lw), samples))
            v1_ratios = tuple(filter(lambda v: v is not None, map(lambda r: r["v1_over_gh"], reports)))
            cyc_lll = _cyclic_shift_lattice_summary(christoffel_word(s_len, m_val), d_val, d_val) if s_len <= 18 else None
            return {
                "S": s_len,
                "m": m_val,
                "D": d_val,
                "words_analysed": len(reports),
                "mean_v1_over_gh": round(sum(v1_ratios) / len(v1_ratios), 6) if v1_ratios else None,
                "any_all_ones_hit": any(map(lambda r: bool(r["all_ones_cycle_vector_recovered"]), reports)),
                "total_small_ternary_hits": sum(map(lambda r: int(r["small_ternary_hits"]), reports)),
                "cyclic_shift_lll": cyc_lll,
                "samples": reports,
            }

        def _foil_case(sm: Tuple[int, int]) -> Dict[str, object]:
            s_len, m_val = sm
            d_minus = (3 ** m_val) - (1 << s_len)
            if d_minus <= 0:
                raise ValueError(f"Expected 3^{m_val} - 2^{s_len} > 0 for 3x-1 foil, got {d_minus}")
            samples: List[Tuple[str, Tuple[int, ...]]] = [("christoffel", christoffel_word(s_len, m_val))]
            if (s_len, m_val) == (11, 7):
                samples.append(("cycle_x17", (1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0)))
            else:
                ballot = generate_ballot_words(s_len, m_val, max_words=max_words)
                samples.extend(map(lambda iw: (f"ballot_{iw[0]}", iw[1]), enumerate(ballot[:4])))
            reports = list(map(lambda lw: _rep_for(d_minus, lw), samples))
            v1_ratios = tuple(filter(lambda v: v is not None, map(lambda r: r["v1_over_gh"], reports)))
            cyc_lll = _cyclic_shift_lattice_summary(samples[-1][1], -d_minus, d_minus) if s_len <= 18 else None
            return {
                "S": s_len,
                "m": m_val,
                "D_minus": d_minus,
                "words_analysed": len(reports),
                "mean_v1_over_gh": round(sum(v1_ratios) / len(v1_ratios), 6) if v1_ratios else None,
                "any_all_ones_hit": any(map(lambda r: bool(r["all_ones_cycle_vector_recovered"]), reports)),
                "total_small_ternary_hits": sum(map(lambda r: int(r["small_ternary_hits"]), reports)),
                "cyclic_shift_lll": cyc_lll,
                "samples": reports,
            }

        return {
            "positive_3p1_cases": list(map(_pos_case, pairs)),
            "foil_3m1_cases": list(map(_foil_case, foil_pairs)),
        }


def probe_superlog_horizon_extinction(
    bits_list: Sequence[int] = DEFAULT_SUPERLOG_BITS,
    multipliers: Sequence[float] = DEFAULT_SUPERLOG_MULTIPLIERS,
    maps: Sequence[str] = VALID_MAPS,
) -> Dict[str, object]:
    """Track survivor counts, empirical `beta(c)`, and carry-active density for `L = c*B`."""
    return SuperlogLatticeLegacySuite().run_superlog_horizon_extinction(
        bits_list=bits_list,
        multipliers=multipliers,
        maps=maps,
    )


def probe_multiblock_checkpoint_decay(
    bits_list: Sequence[int] = DEFAULT_SUPERLOG_BITS,
    k_values: Sequence[int] = DEFAULT_MULTIBLOCK_K,
    maps: Sequence[str] = VALID_MAPS,
) -> Dict[str, object]:
    """Measure checkpoint survivor decay exponents at `L = k*B` and `L = k*(B//2)`."""
    return SuperlogLatticeLegacySuite().run_multiblock_checkpoint_decay(
        bits_list=bits_list,
        k_values=k_values,
        maps=maps,
    )


def probe_wall2_global_lattice(
    pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13)),
    foil_pairs: Sequence[Tuple[int, int]] = ((11, 7), (19, 12)),
    max_words: int = 3000,
) -> Dict[str, object]:
    """Compare global modular knapsack LLL reduction across `3x+1` and `3x-1` cycle pairs."""
    return SuperlogLatticeLegacySuite().run_wall2_global_lattice(
        pairs=pairs,
        foil_pairs=foil_pairs,
        max_words=max_words,
    )


def run_superlog_and_lattice_probes(
    bits_list: Sequence[int] = DEFAULT_SUPERLOG_BITS,
    multipliers: Sequence[float] = DEFAULT_SUPERLOG_MULTIPLIERS,
    k_values: Sequence[int] = DEFAULT_MULTIBLOCK_K,
    lattice_pairs: Sequence[Tuple[int, int]] = ((18, 11), (20, 12), (21, 13)),
    foil_pairs: Sequence[Tuple[int, int]] = ((11, 7), (19, 12)),
    max_words: int = 3000,
) -> Dict[str, object]:
    """Run Track 1 (superlog-horizon + multiblock-decay) and Track 3 (wall2-lattice) probes."""
    suite = SuperlogLatticeLegacySuite()
    return {
        "superlog_horizon": suite.run_superlog_horizon_extinction(bits_list=bits_list, multipliers=multipliers),
        "multiblock_decay": suite.run_multiblock_checkpoint_decay(bits_list=bits_list, k_values=k_values),
        "wall2_lattice": suite.run_wall2_global_lattice(pairs=lattice_pairs, foil_pairs=foil_pairs, max_words=max_words),
    }


__all__ = [
    "CRITICAL_CHECKPOINT_BETA",
    "DEFAULT_MULTIBLOCK_K",
    "DEFAULT_SUPERLOG_BITS",
    "DEFAULT_SUPERLOG_MULTIPLIERS",
    "SuperlogLatticeLegacySuite",
    "lll_reduce",
    "probe_multiblock_checkpoint_decay",
    "probe_superlog_horizon_extinction",
    "probe_wall2_global_lattice",
    "run_superlog_and_lattice_probes",
]

# APAF Bioinformatics | superlog_and_lattice_probes.py | Approved | 2026-12-19
