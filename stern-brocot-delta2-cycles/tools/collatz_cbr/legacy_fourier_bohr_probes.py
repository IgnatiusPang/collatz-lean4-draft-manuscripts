"""Merged loop-free OOP legacy probes for Fourier L1, Bohr extension, Korec, & Wall 1 disjointness."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, islice, product, takewhile
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .core import (
    VALID_MAPS,
    ballot_cone_depth,
    binary_entropy,
    forward_strict_ballot_words,
    is_strict_ballot,
    orbit_prefix_with_min,
    popcount,
    shortcut_step,
    signed_mod,
    trace_ballot_orbit,
    word_stats,
)
from .reciprocity import cycle_sum_C
from .sign_asymmetric_probes import (
    probe_a1_lsb_avalanche_and_carry_fuel,
    probe_b1_cyclic_minimum_polytope,
)


def _single_zero_run_word(u_val: int, r_val: int, m_val: int) -> Tuple[int, ...]:
    s_len = m_val + r_val
    return tuple(map(lambda k: 1 if (k < u_val or u_val + r_val <= k) else 0, range(s_len)))


def _totient(n_val: int) -> int:
    return sum(map(lambda k: int(math.gcd(k, n_val) == 1), range(1, n_val + 1)))


def _swap_cosine_ub_dp_functional(b_len: int, m1: int, eta: int) -> float:
    p_pairs = b_len // 2
    p3 = 3 ** m1

    def _step_pair(state: Tuple[Tuple[float, ...], int], _s: int) -> Tuple[Tuple[float, ...], int]:
        dp, p2 = state
        base = (eta * p2) % p3

        def _cos_at(j_plus_1: int) -> float:
            p3_j = 3 ** j_plus_1
            rem = abs(signed_mod(base, p3_j))
            return abs(math.cos(math.pi * (rem / p3_j)))

        def _next_entry(j_val: int) -> float:
            v0 = dp[j_val]
            v1 = (2.0 * _cos_at(j_val) * dp[j_val - 1]) if j_val >= 1 else 0.0
            v2 = dp[j_val - 2] if j_val >= 2 else 0.0
            return v0 + v1 + v2

        return tuple(map(_next_entry, range(m1 + 1))), (p2 * 4) % p3

    init_dp = (1.0,) + (0.0,) * m1
    final_dp, _ = reduce(_step_pair, range(p_pairs), (init_dp, 1))
    if b_len % 2 == 1:
        final_dp = tuple(map(lambda j: final_dp[j] + (final_dp[j - 1] if j >= 1 else 0.0), range(m1 + 1)))
    return final_dp[m1] / math.comb(b_len, m1)


def _min_all_paths_phase_dp(b_len: int, m1: int, eta: int, thresh: float = 1.0 / 26.0) -> Tuple[float, int]:
    p_pairs = b_len // 2
    p3 = 3 ** m1
    inf_f = 1e18
    inf_i = 10 ** 9

    def _step_pair(state: Tuple[Tuple[float, ...], Tuple[int, ...], int], _s: int):
        dp_sq, dp_cnt, p2 = state
        base = (eta * p2) % p3

        def _cost_at(j_val: int) -> Tuple[float, int]:
            if j_val >= m1:
                return 0.0, 0
            p3_j = 3 ** (j_val + 1)
            th = abs(signed_mod(base, p3_j)) / p3_j
            return th * th, 1 if th >= thresh else 0

        costs = tuple(map(_cost_at, range(m1 + 1)))

        def _best_sq(j_val: int) -> float:
            return min(
                map(
                    lambda dj: dp_sq[j_val - dj] + costs[j_val - dj][0]
                    if j_val >= dj and dp_sq[j_val - dj] < inf_f
                    else inf_f,
                    (0, 1, 2),
                )
            )

        def _best_cnt(j_val: int) -> int:
            return min(
                map(
                    lambda dj: dp_cnt[j_val - dj] + costs[j_val - dj][1]
                    if j_val >= dj and dp_cnt[j_val - dj] < inf_i
                    else inf_i,
                    (0, 1, 2),
                )
            )

        return tuple(map(_best_sq, range(m1 + 1))), tuple(map(_best_cnt, range(m1 + 1))), (p2 * 4) % p3

    init_sq = (0.0,) + (inf_f,) * m1
    init_cnt = (0,) + (inf_i,) * m1
    out_sq, out_cnt, _ = reduce(_step_pair, range(p_pairs), (init_sq, init_cnt, 1))
    return out_sq[m1], out_cnt[m1]


def _slice_l1_metrics(ind, word_len: int) -> Dict[str, object]:
    import numpy as np

    n_len = int(ind.shape[0])
    card = int(np.sum(ind))
    abs_hat = np.abs(np.fft.fft(ind))
    wiener_l1 = float(np.sum(abs_hat) / n_len)
    s1 = float(np.sum(abs_hat) / card) if card > 0 else 0.0
    gamma1 = math.log2(s1) / word_len if s1 > 0.0 else 0.0
    entropy_exp = math.log2(card) / word_len if card > 0 else 0.0
    return {
        "card": card,
        "density": round(card / n_len, 6),
        "entropy_exp": round(entropy_exp, 6),
        "wiener_l1": round(wiener_l1, 6),
        "S1": round(s1, 6),
        "gamma1": round(gamma1, 6),
        "wiener_l1_over_sqrt_card": round(wiener_l1 / math.sqrt(card), 6) if card > 0 else 0.0,
    }


def _count_backward_paths(start_y: int, depth: int, mult: int) -> Dict[str, object]:
    def _expand_step(
        states: Tuple[Tuple[int, int, int, bool], ...],
        _step_idx: int,
    ) -> Tuple[Tuple[int, int, int, bool], ...]:
        def _children(st: Tuple[int, int, int, bool]) -> Tuple[Tuple[int, int, int, bool], ...]:
            cur, p2, pm, all_cone = st
            np2 = p2 << 1
            out = ((2 * cur, np2, pm, all_cone and (np2 < pm)),)
            if (2 * cur - 1) % mult == 0:
                prev_odd = (2 * cur - 1) // mult
                if prev_odd >= 1 and (prev_odd & 1) == 1:
                    npm = pm * mult
                    out = out + ((prev_odd, np2, npm, all_cone and (np2 < npm)),)
            return out

        return reduce(lambda a, b: a + b, map(_children, states), ())

    leaves = reduce(_expand_step, range(depth), ((start_y, 1, 1, True),))
    cone_leaves = tuple(filter(lambda st: st[1] < st[2], leaves))
    all_cone_cnt = sum(map(lambda st: 1 if st[3] else 0, cone_leaves))
    origins = frozenset(map(lambda st: st[0], cone_leaves))
    return {
        "start_y": start_y,
        "depth": depth,
        "mult": mult,
        "total_integer_paths": len(leaves),
        "endpoint_cone_paths": len(cone_leaves),
        "all_prefix_cone_paths": all_cone_cnt,
        "unique_cone_origins": len(origins),
        "min_cone_origin": min(origins) if origins else None,
        "effective_rate_cone": round(math.log2(len(cone_leaves)) / depth, 4) if cone_leaves else 0.0,
    }


def _check_shell_bijection_row(b_len: int) -> Dict[str, int]:
    lo, hi = 1 << b_len, 1 << (b_len + 1)
    stats = tuple(map(lambda x0: (x0, orbit_prefix_with_min(x0, b_len, "3x+1")), range(lo, hi)))
    words = frozenset(map(lambda st: st[1][1], stats))
    telescoping_viol = sum(
        map(
            lambda st: int(
                not (
                    ((1 << b_len) * (st[1][2] ** sum(st[1][1])) * st[1][0])
                    <= (((3 * st[1][2] + 1) ** sum(st[1][1])) * st[0])
                )
            ),
            stats,
        )
    )
    lower_bound_viol = sum(map(lambda st: int(not ((3 ** sum(st[1][1])) <= st[1][0])), stats))
    mid_count = sum(map(lambda st: int((3 ** b_len) <= (st[1][0] ** 2)), stats))

    def _minus_bad(x0: int) -> int:
        end_m, bits_m, _ = orbit_prefix_with_min(x0, b_len, "3x-1")
        return int(((1 << b_len) * end_m) > ((3 ** sum(bits_m)) * x0))

    return {
        "B": b_len,
        "bijection_mismatches": abs(len(words) - (1 << b_len)),
        "telescoping_violations": telescoping_viol,
        "lower_bound_violations": lower_bound_viol,
        "midpoint_count": mid_count,
        "midpoint_violations": int(2 * mid_count < (1 << b_len)),
        "minus_upper_violations": sum(map(_minus_bad, range(lo, hi))),
    }


def _survival_frac(b_len: int, theta: float) -> float:
    lo, hi = 1 << b_len, 1 << (b_len + 1)

    def _survives(x0: int) -> bool:
        thresh = x0 ** theta
        stream = accumulate(range(b_len), lambda cur, _: shortcut_step(cur), initial=x0)
        return all(map(lambda val: (val * 1.0) >= thresh, stream))

    return round(sum(map(lambda x0: int(_survives(x0)), range(lo, hi))) / (1 << b_len), 6)


def _ghost_decile_candidates() -> List[Dict[str, object]]:
    def _valid_pair(ur: Tuple[int, int]) -> bool:
        u_val, r_val = ur
        return (1 << (u_val + r_val)) < (3 ** u_val) and (0.0 < (((1 << r_val) - 1) * ((2.0 / 3.0) ** u_val)) < 1.0)

    u_r_pairs = tuple(filter(_valid_pair, product(range(2, 24), range(1, 20))))

    def _pick_decile(d_idx: int) -> Dict[str, object]:
        lo, hi = d_idx * 0.1, (d_idx + 1) * 0.1
        matches = tuple(filter(lambda ur: lo < (((1 << ur[1]) - 1) * ((2.0 / 3.0) ** ur[0])) < hi, u_r_pairs))
        if not matches:
            return {"decile": d_idx, "found": False, "ratio": -1.0}
        best_u, best_r = min(matches, key=lambda ur: ur[0] + ur[1])

        def _ok_m(m_val: int) -> bool:
            denom = (3 ** m_val) - (1 << (m_val + best_r))
            if denom <= 0:
                return False
            num = ((1 << best_r) - 1) * (1 << best_u) * (3 ** (m_val - best_u))
            return num < denom and lo < (num / denom) < hi

        m_min = next(filter(_ok_m, range(best_u, best_u + 15)))
        denom = (3 ** m_min) - (1 << (m_min + best_r))
        num = ((1 << best_r) - 1) * (1 << best_u) * (3 ** (m_min - best_u))
        return {
            "decile": d_idx,
            "found": True,
            "u": best_u,
            "r": best_r,
            "m": m_min,
            "limit_ratio": round(((1 << best_r) - 1) * ((2.0 / 3.0) ** best_u), 6),
            "Z_over_D": round(num / denom, 6),
        }

    return list(map(_pick_decile, range(10)))


@dataclass(frozen=True)
class FourierBohrLegacySuite:
    """Immutable OOP suite unifying Fourier L1, Bohr extension, Korec, & Wall 1 disjointness probes."""

    def run_ballot_fourier_l1(
        self,
        word_lengths: Sequence[int] = (8, 10, 12, 14, 16),
        box_bits_list: Sequence[int] = (2, 3, 4),
    ) -> Dict[str, object]:
        import numpy as np

        if max(word_lengths) > 18:
            raise ValueError("Keep word_lengths <= 18 for exact full ballot-word FFTs")

        def _eval_length(word_len: int) -> Dict[str, object]:
            n_len = 1 << word_len
            mask = n_len - 1
            words = forward_strict_ballot_words(word_len)
            ind_plus = np.zeros(n_len, dtype=np.float64)
            ind_minus = np.zeros(n_len, dtype=np.float64)
            m_counts: Counter = Counter()
            z_by_m: Dict[int, List[int]] = {}

            def _record_word(w: Tuple[int, ...]) -> None:
                m_val = sum(w)
                c_val = cycle_sum_C(w)
                inv3m = pow(pow(3, m_val, n_len), -1, n_len)
                zp = (-c_val * inv3m) & mask
                zm = (-zp) & mask
                ind_plus[zp] = 1.0
                ind_minus[zm] = 1.0
                m_counts[m_val] += 1
                z_by_m.setdefault(m_val, []).append(zp)

            _ = tuple(map(_record_word, words))
            peak_m, _ = max(m_counts.items(), key=lambda kv: (kv[1], kv[0]))
            ind_peak = np.zeros(n_len, dtype=np.float64)
            ind_peak[np.array(z_by_m[peak_m], dtype=np.int64)] = 1.0

            hat_plus = np.fft.fft(ind_plus)
            hat_minus = np.fft.fft(ind_minus)
            abs_plus = np.abs(hat_plus)
            abs_minus = np.abs(hat_minus)
            full_metrics = _slice_l1_metrics(ind_plus, word_len)
            peak_metrics = _slice_l1_metrics(ind_peak, word_len)
            card = int(full_metrics["card"])
            wiener_total = float(np.sum(abs_plus))
            xi = np.arange(n_len, dtype=np.int64)
            freq_dist = np.minimum(xi, n_len - xi)
            x_idx = np.arange(n_len, dtype=np.float64)

            def _eval_box(b_len: int) -> Dict[str, object]:
                lo, hi = 1 << b_len, 1 << (b_len + 1)
                ind_box = np.zeros(n_len, dtype=np.float64)
                ind_box[lo:hi] = 1.0
                centre = 3 * (1 << (b_len - 1))
                w_fejer = np.maximum(0.0, 2.0 * (1.0 - np.abs(x_idx - centre) / float(1 << b_len)))
                hat_box = np.fft.fft(ind_box)
                hat_fejer = np.fft.fft(w_fejer)
                hits_plus = int(np.sum(ind_plus * ind_box))
                hits_minus = int(np.sum(ind_minus * ind_box))
                unsigned_l1_err_box = float(np.sum(abs_plus[1:] * np.abs(hat_box[1:])) / n_len)
                unsigned_l1_err_fejer = float(np.sum(abs_plus[1:] * np.abs(hat_fejer[1:])) / n_len)
                signed_imag_diff = float(2.0 * np.sum(np.imag(hat_plus) * np.imag(hat_box)) / n_len)
                if abs(signed_imag_diff - (hits_plus - hits_minus)) >= 1e-6:
                    raise AssertionError("Plancherel imaginary-part identity mismatch")
                low_freq_share = float(np.sum(abs_plus[freq_dist <= (n_len // lo)]) / wiener_total) if wiener_total > 0.0 else 0.0
                return {
                    "B": b_len,
                    "hits_plus": hits_plus,
                    "hits_minus": hits_minus,
                    "main_term": round(card * lo / n_len, 6),
                    "unsigned_l1_err_box": round(unsigned_l1_err_box, 6),
                    "fejer_main": round(card * float(np.sum(w_fejer)) / n_len, 6),
                    "unsigned_l1_err_fejer": round(unsigned_l1_err_fejer, 6),
                    "fejer_err_log2_over_L": round(math.log2(unsigned_l1_err_fejer) / word_len, 6)
                    if unsigned_l1_err_fejer > 0.0
                    else 0.0,
                    "signed_imag_diff_box": round(signed_imag_diff, 8),
                    "plancherel_diff_err": round(abs(signed_imag_diff - (hits_plus - hits_minus)), 10),
                    "low_freq_l1_share": round(low_freq_share, 6),
                }

            valid_boxes = filter(lambda b: (1 << (b + 2)) <= n_len, box_bits_list)
            return {
                "L": word_len,
                "N": n_len,
                **full_metrics,
                "max_abs_diff_3x_plus_minus": float(np.max(np.abs(abs_plus - abs_minus))),
                "peak_m": int(peak_m),
                "peak_slice": peak_metrics,
                "boxes": list(map(_eval_box, valid_boxes)),
            }

        p0 = math.log(2, 3)
        return {
            "word_lengths": list(word_lengths),
            "box_bits_list": list(box_bits_list),
            "entropy_ref_H2_log3_2": round(binary_entropy(p0), 6),
            "rows": list(map(_eval_length, word_lengths)),
        }

    def run_horizon_extension_near_critical_bohr(
        self,
        B_dp_list: Sequence[int] = (20, 40, 60, 80),
    ) -> Dict[str, object]:
        def _check_b_shift(b_len: int) -> int:
            pow2b = 1 << b_len

            def _check_r(r_val: int) -> int:
                yr, m1, wc, bits_r, _ = trace_ballot_orbit(r_val, b_len, "3x+1")
                p3 = 3 ** m1
                yw = (wc * pow(pow2b, -1, p3)) % p3

                def _check_k(k_sh: int) -> int:
                    yk, mk, _, bits_k, _ = trace_ballot_orbit(k_sh * pow2b + r_val, b_len, "3x+1")
                    return 0 if (yr == yw and mk == m1 and bits_k == bits_r and yk == k_sh * p3 + yr) else 1

                return (0 if yr < p3 else 1) + sum(map(_check_k, (1, 2, 3)))

            return sum(map(_check_r, range(pow2b)))

        p0 = math.log(2.0) / math.log(3.0)
        h_crit = binary_entropy(p0)
        h_16_25 = binary_entropy(16.0 / 25.0)
        h_14_25 = binary_entropy(14.0 / 25.0)

        def _check_near_crit(pair: Tuple[int, int]) -> int:
            b_len, k_ext = pair
            pow2b = 1 << b_len

            def _check_seed(r_val: int) -> int:
                _, m_tot, _, bits_tot, ok_tot = trace_ballot_orbit(pow2b + r_val, b_len + k_ext, "3x+1")
                if not ok_tot:
                    return 0
                m1 = sum(bits_tot[:b_len])
                return 0 if (25 * m1 >= 16 * b_len or 25 * (m_tot - m1) > 14 * k_ext) else 1

            return sum(map(_check_seed, range(pow2b)))

        triples = tuple(product(range(6), range(1, 6), (0, 1, 2)))

        def _check_rigidity(eta: int) -> int:
            def _pair(item: Tuple[int, int, int]) -> int:
                t_val, j_val, dj = item
                p3_a = 3 ** (j_val + 1)
                p3_b = 3 ** (j_val + dj + 1)
                ua = signed_mod(eta * (1 << (2 * t_val)), p3_a)
                ub = signed_mod(eta * (1 << (2 * t_val + 2)), p3_b)
                return 1 if (26 * abs(ua) < p3_a and 26 * abs(ub) < p3_b and ub != 4 * ua) else 0

            return sum(map(_pair, triples))

        ua_fals = signed_mod(28, 27)
        ub_fals = signed_mod(4 * 28, 243)

        def _eval_dp(b_len: int) -> Dict[str, object]:
            m1 = int(b_len * p0) + 1
            k_ext = max(1, b_len // 40)
            p3 = 3 ** m1
            eta_bohr = pow(1 << (b_len + k_ext), -1, p3)
            ub_bohr = _swap_cosine_ub_dp_functional(b_len, m1, eta_bohr)
            ub_one = _swap_cosine_ub_dp_functional(b_len, m1, 1)
            sq_bohr, hits_bohr = _min_all_paths_phase_dp(b_len, m1, eta_bohr)
            sq_one, hits_one = _min_all_paths_phase_dp(b_len, m1, 1)
            return {
                "B": b_len,
                "m1": m1,
                "k": k_ext,
                "ub_bohr": round(ub_bohr, 8),
                "log2_ub_bohr_over_B": round(math.log2(ub_bohr) / b_len, 6),
                "ub_eta1": round(ub_one, 6),
                "min_sq_bohr": round(sq_bohr, 6),
                "min_hits_bohr": hits_bohr,
                "min_sq_eta1": round(sq_one, 6),
                "min_hits_eta1": hits_one,
            }

        dp_rows = tuple(map(_eval_dp, B_dp_list))
        return {
            "shell_shift_violations": sum(map(_check_b_shift, range(1, 7))),
            "h_crit_log3_2": round(h_crit, 6),
            "h_high_16_25": round(h_16_25, 6),
            "h_cont_14_25": round(h_14_25, 6),
            "high_weight_entropy_drop_ok": bool(h_16_25 < h_crit and h_14_25 < 1.0),
            "near_critical_continuation_violations": sum(map(_check_near_crit, ((4, 1), (7, 2), (8, 2), (11, 3)))),
            "bohr_rigidity_violations": sum(map(_check_rigidity, (1, 5, 19, 137, 1640, 5319))),
            "falsifier_rigidity_boundary_fired": bool(
                26 * abs(ua_fals) < 27 and ub_fals != 4 * ua_fals and 26 * abs(ub_fals) >= 243
            ),
            "dp_rows": dp_rows,
            "bohr_beats_eta1_monotone_ok": bool(
                len(dp_rows) >= 2
                and dp_rows[-1]["ub_bohr"] < dp_rows[0]["ub_bohr"]
                and dp_rows[-1]["min_hits_bohr"] > dp_rows[0]["min_hits_bohr"]
                and dp_rows[-1]["min_hits_eta1"] == dp_rows[0]["min_hits_eta1"]
            ),
        }

    def run_korec_and_ghost_density(self) -> Dict[str, object]:
        bijection_rows = list(map(_check_shell_bijection_row, range(1, 9)))
        phase_rows = list(
            map(
                lambda b: {
                    "B": b,
                    "subcritical_theta_065": _survival_frac(b, 0.65),
                    "supercritical_theta_090": _survival_frac(b, 0.90),
                },
                (8, 10, 12),
            )
        )

        def _even_defect_l(length: int) -> int:
            def _bad(mask: int) -> int:
                bits = tuple(map(lambda k: (mask >> k) & 1, range(length)))
                ones, wc, zc = word_stats(length, bits)
                return int((wc + (1 << length)) != ((3 ** ones) + zc))

            return sum(map(_bad, range(1 << length)))

        def _single_zero_bad(params: Tuple[int, int, int]) -> int:
            m_val, u_val, r_val = params
            if u_val > m_val:
                return 0
            w = _single_zero_run_word(u_val, r_val, m_val)
            ones, _wc, zc = word_stats(m_val + r_val, w)
            expected_zc = ((1 << r_val) - 1) * (1 << u_val) * (3 ** (m_val - u_val))
            return int(ones != m_val or zc != expected_zc) + int((1 << (u_val + r_val)) < (3 ** u_val) and not is_strict_ballot(w))

        sz_params = product(range(2, 9), range(1, 9), range(1, 6))
        decile_rows = _ghost_decile_candidates()
        u_w, r_w, m_w = 4, 1, 5
        w_lift = _single_zero_run_word(u_w, r_w, m_w)
        _, _, zc_w = word_stats(m_w + r_w, w_lift)
        d_w = (3 ** m_w) - (1 << (m_w + r_w))
        b_w = _totient(d_w)
        num_w = zc_w * (1 << (21 * b_w)) - (d_w + zc_w)
        div_ok = (d_w + zc_w < (1 << (21 * b_w))) and (num_w % d_w == 0)
        z_b = num_w // d_w if div_ok else -1
        exact_lift = {
            "u": u_w,
            "r": r_w,
            "m": m_w,
            "D": d_w,
            "B": b_w,
            "div_ok": div_ok,
            "shell_ratio": round((z_b >> b_w) / (1 << (20 * b_w)), 8) if div_ok else -1.0,
            "Z_over_D": round(zc_w / d_w, 8),
        }
        lin_viol = sum(
            map(lambda b: int((3 ** (11 * b)) * (1 << (b + 1)) + ((11 * b) * (3 ** (11 * b))) // 3 >= (1 << (21 * b))), range(2, 9))
        )
        return {
            "theta_crit": round(math.log(3.0) / (2.0 * math.log(2.0)), 6),
            "bijection_rows": bijection_rows,
            "bijection_mismatches": sum(map(lambda r: r["bijection_mismatches"], bijection_rows)),
            "telescoping_violations": sum(map(lambda r: r["telescoping_violations"], bijection_rows)),
            "lower_bound_violations": sum(map(lambda r: r["lower_bound_violations"], bijection_rows)),
            "midpoint_violations": sum(map(lambda r: r["midpoint_violations"], bijection_rows)),
            "minus_upper_violations": sum(map(lambda r: r["minus_upper_violations"], bijection_rows)),
            "phase_transition_rows": phase_rows,
            "even_defect_violations": sum(map(_even_defect_l, range(8))),
            "single_zero_run_violations": sum(map(_single_zero_bad, sz_params)),
            "decile_rows": decile_rows,
            "covered_deciles": sum(map(lambda r: int(bool(r["found"])), decile_rows)),
            "exact_lift_witness": exact_lift,
            "linear_weight_evacuation_violations": lin_viol,
        }

    def run_linear_horizon_disjointness(
        self,
        max_bits: int = 16,
        word_lengths: Sequence[int] = (10, 12, 14, 16),
        seed_bits_list: Sequence[int] = (2, 3, 4),
    ) -> Dict[str, object]:
        if max_bits < 4 or max_bits > 18:
            raise ValueError("Keep max_bits in [4, 18] for interactive scans")
        horizon_cap = max(80, 22 * max_bits)

        def _depth_for_map(map_name: str) -> Tuple[str, List[Dict[str, object]]]:
            def _step_b(state: Tuple[int, int, Tuple[Dict[str, object], ...]], b_len: int):
                run_max, run_wit, rows = state
                lo = 1 if b_len == 4 else (1 << (b_len - 1)) + 1
                hi = 1 << b_len
                best_d, best_w = reduce(
                    lambda best, cand: cand if cand[0] > best[0] else best,
                    map(lambda x0: (ballot_cone_depth(x0, max_steps=horizon_cap, r=None, map_name=map_name), x0), range(lo, hi, 2)),
                    (run_max, run_wit),
                )
                row: Dict[str, object] = {
                    "B": b_len,
                    "L_max": best_d,
                    "L_max_over_B": round(best_d / b_len, 4),
                    "witness_x0": best_w,
                }
                return best_d, best_w, rows + (row,)

            _, _, out_rows = reduce(_step_b, range(4, max_bits + 1), (0, 1, ()))
            return map_name, list(out_rows)

        depth_by_map = dict(map(_depth_for_map, VALID_MAPS))

        def _disjoint_for_l(word_len: int) -> Tuple[Dict[str, object], ...]:
            if word_len > 18:
                raise ValueError("Keep L <= 18 for exact full ballot-word enumeration")
            words = forward_strict_ballot_words(word_len)
            mod_2l = 1 << word_len
            mask = mod_2l - 1
            z_vals = tuple(
                map(
                    lambda w: (-cycle_sum_C(w) * pow(pow(3, sum(w), mod_2l), -1, mod_2l)) & mask,
                    words,
                )
            )
            distinct_res = len(frozenset(z_vals))

            def _box_row(b_len: int) -> Dict[str, object]:
                bound = 1 << b_len
                hits = tuple(filter(lambda z: 1 <= z < bound, z_vals))
                non_hits = tuple(filter(lambda z: z >= bound, z_vals))
                return {
                    "L": word_len,
                    "B": b_len,
                    "ballot_words": len(words),
                    "distinct_z_mod_2L": distinct_res,
                    "hits_in_1_to_2B": len(hits),
                    "sample_hits": sorted(hits)[:6],
                    "min_top_bit_popcount_nonhit": min(map(lambda z: popcount(z >> b_len), non_hits)) if non_hits else 0,
                    "min_nonhit_z_over_2B": round((min(non_hits) if non_hits else 0) / bound, 3),
                }

            return tuple(map(_box_row, seed_bits_list))

        disjoint_rows = list(reduce(lambda a, b: a + b, map(_disjoint_for_l, word_lengths), ()))
        return {
            "max_bits": max_bits,
            "lagarias_weiss_ref_L_over_B": 4.819,
            "entropy_threshold_L_over_B": 21.0,
            "L_max_by_map": depth_by_map,
            "modular_disjointness": disjoint_rows,
        }

    def run_backward_ifs_branching(
        self,
        depths: Sequence[int] = (8, 10, 12),
        targets: Sequence[int] = (5, 7, 11, 27),
    ) -> Dict[str, object]:
        if any(map(lambda k: k > 15, depths)):
            raise ValueError("Keep backward IFS depth <= 15")
        pairs = tuple(product(depths, targets))
        return {
            "unconstrained_ballot_exponent_3x1": 0.9500,
            "paths_3x_plus_1": list(map(lambda ky: _count_backward_paths(ky[1], ky[0], mult=3), pairs)),
            "paths_5x_plus_1": list(map(lambda ky: _count_backward_paths(ky[1], ky[0], mult=5), pairs)),
        }


def probe_ballot_fourier_l1(
    word_lengths: Sequence[int] = (8, 10, 12, 14, 16),
    box_bits_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Measure exact DFT l1 norms of strict ballot-cone preimages."""
    return FourierBohrLegacySuite().run_ballot_fourier_l1(word_lengths=word_lengths, box_bits_list=box_bits_list)


def run_fourier_l1_probes(
    word_lengths: Sequence[int] = (8, 10, 12, 14, 16),
    box_bits_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Run the Chow-Varju-Yu inspired Fourier l1-norm probe suite."""
    return {"ballot_fourier_l1": probe_ballot_fourier_l1(word_lengths=word_lengths, box_bits_list=box_bits_list)}


def probe_horizon_extension_near_critical_bohr(
    B_dp_list: Sequence[int] = (20, 40, 60, 80),
) -> Dict[str, object]:
    """Verify #581 exact shell-shift, near-critical band thinning, Bohr rigidity, and DE-0202 scaling."""
    return FourierBohrLegacySuite().run_horizon_extension_near_critical_bohr(B_dp_list=B_dp_list)


def probe_korec_phase_transition_and_ghost_topological_density() -> Dict[str, object]:
    """Verify #571 (Korec phase transition) and #572 (ghost [0, 1] density)."""
    return FourierBohrLegacySuite().run_korec_and_ghost_density()


def probe_linear_horizon_disjointness(
    max_bits: int = 16,
    word_lengths: Sequence[int] = (10, 12, 14, 16),
    seed_bits_list: Sequence[int] = (2, 3, 4),
) -> Dict[str, object]:
    """Probe W1-1: Scan `L_max(B)/B` up to `2^B` and test `C_L` disjointness."""
    return FourierBohrLegacySuite().run_linear_horizon_disjointness(
        max_bits=max_bits,
        word_lengths=word_lengths,
        seed_bits_list=seed_bits_list,
    )


def probe_backward_ifs_branching(
    depths: Sequence[int] = (8, 10, 12),
    targets: Sequence[int] = (5, 7, 11, 27),
) -> Dict[str, object]:
    """Probe W1-3: Compare integer-admissible backward f0/f1 IFS branching rate."""
    return FourierBohrLegacySuite().run_backward_ifs_branching(depths=depths, targets=targets)


def run_all_wall1_disjointness_probes(
    max_bits: int = 16,
    room0_bits: Sequence[int] = (10, 12, 14),
    seam_max_words: int = 5000,
) -> Dict[str, object]:
    """Run probes W1-1, W1-3 together with reused A1 and B1 probes."""
    return {
        "probe_w1_1_disjointness": probe_linear_horizon_disjointness(max_bits=max_bits),
        "probe_w1_2_a1_reuse": probe_a1_lsb_avalanche_and_carry_fuel(bits_list=tuple(room0_bits)),
        "probe_w1_3_backward_ifs": probe_backward_ifs_branching(),
        "probe_w2_1_b1_reuse": probe_b1_cyclic_minimum_polytope(max_words=seam_max_words),
    }


# APAF Bioinformatics | legacy_fourier_bohr_probes.py | Approved | 2026-12-19
