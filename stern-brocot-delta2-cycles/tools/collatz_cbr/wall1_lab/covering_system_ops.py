"""Exact mixed-modulus covering-system, BBMST distortion, and Korec-Znam packing primitives.

Provides an unclamped arbitrary-precision integer strict-ballot and first-exit walker
(`L <= 18+`, avoiding `ExactAdelicPrunedTree`'s `L <= 16` clamp), backward/mixed coalescence
generators, exact finite-height `sigma` vs. coefficient `tau` stopping comparison, matched
random controls (`ballot2_rand`, `matched_cov_rand`), exact `Fraction` 3-stage BBMST
second-moment distortion, divisor-lattice prime-implicant cover extraction, Korec-Znam
prime-power multiplicity audits, and distinct-modulus residual packing capacity.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import accumulate, product, repeat
import math
import operator
import random
from typing import Dict, List, Optional, Sequence, Tuple

__all__ = (
    "audit_korec_znam_constraints",
    "build_backward_coalescence_classes",
    "build_strict_ballot_and_stopping_system",
    "choose_critical_mixed_modulus",
    "compute_bbmst_stage_distortion",
    "compute_distinct_modulus_packing",
    "exact_stopping_vs_coeff_stopping",
    "extract_prime_implicant_cover",
    "is_orbit_aperiodic_int",
    "sample_ballot2_random_survivors",
    "sample_matched_modulus_random_cover",
    "verify_first_mixed_zero_mod3_coalescence",
)

NEG1_POLES: frozenset = frozenset((1, 5, 17))


def _pow_table(base: int, max_exp: int) -> Tuple[int, ...]:
    return tuple(accumulate(repeat(base, max_exp), operator.mul, initial=1))


def _fmt_frac(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}" if val.denominator <= 10 ** 9 else f"{float(val):.8g}"


def _class_mask_int(res: int, mod_d: int, mod_m: int) -> int:
    cnt = mod_m // mod_d
    return (((1 << (mod_d * cnt)) - 1) // ((1 << mod_d) - 1)) << res


def _empty_bits_from_mask(empty_mask: Tuple[bool, ...]) -> int:
    return reduce(lambda acc, kv: (acc | (1 << kv[0])) if kv[1] else acc, enumerate(empty_mask), 0)


def is_orbit_aperiodic_int(a_val: int, c_val: int, x0: int, horizon_l: int) -> bool:
    """Return True iff the `horizon_l`-step shortcut orbit from `x0` has distinct states."""
    seen = set((x0,))

    def _step(acc: Tuple[int, bool], _t: int) -> Tuple[int, bool]:
        cur, ok = acc
        if not ok:
            return acc
        nxt = ((a_val * cur + c_val) >> 1) if (cur & 1) else (cur >> 1)
        if nxt in seen:
            return (nxt, False)
        seen.add(nxt)
        return (nxt, True)

    return bool(reduce(_step, range(horizon_l), (x0, True))[1])


@lru_cache(maxsize=256)
def build_strict_ballot_and_stopping_system(
    a_val: int, c_val: int, horizon_l: int, excise_poles: bool = True,
) -> Dict[str, object]:
    """Enumerate exact strict-ballot leaves and first-exit dyadic classes without `L <= 16` clamp."""
    eff_l = max(1, int(horizon_l))
    pow_a = _pow_table(a_val, eff_l + 2)
    exit_cap = min(eff_l, 12)
    exit_counts: List[int] = [0]
    exit_compact: List[Tuple[int, int]] = []

    def _expand_depth(nodes: Tuple[Tuple[int, int, int], ...], t_idx: int) -> Tuple[Tuple[int, int, int], ...]:
        next_t, p2_next, bit_z = t_idx + 1, 1 << (t_idx + 1), 1 << t_idx
        surv: List[Tuple[int, int, int]] = []
        n_ex = [0]
        rec_ex = next_t <= exit_cap

        def _visit(_u: None, nd: Tuple[int, int, int]) -> None:
            z_cur, x_cur, m_cur = nd
            b0 = x_cur & 1
            m0 = m_cur + b0
            if pow_a[m0] > p2_next:
                surv.append((z_cur, ((a_val * x_cur + c_val) >> 1) if b0 else (x_cur >> 1), m0))
            else:
                n_ex[0] += 1
                if rec_ex:
                    exit_compact.append((z_cur, next_t))
            x1_in = x_cur + pow_a[m_cur]
            b1 = x1_in & 1
            m1, z1 = m_cur + b1, z_cur | bit_z
            if pow_a[m1] > p2_next:
                surv.append((z1, ((a_val * x1_in + c_val) >> 1) if b1 else (x1_in >> 1), m1))
            else:
                n_ex[0] += 1
                if rec_ex:
                    exit_compact.append((z1, next_t))
            return None

        reduce(_visit, nodes, None)
        exit_counts.append(n_ex[0])
        return tuple(surv)

    leaves = reduce(_expand_depth, range(eff_l), ((0, 0, 0),))
    raw_z = tuple(map(lambda nd: nd[0], leaves))
    raw_x = tuple(map(lambda nd: nd[1], leaves))
    raw_m = tuple(map(lambda nd: nd[2], leaves))
    all_ones_z = (1 << eff_l) - 1

    def _keep_aper(nd: Tuple[int, int, int]) -> bool:
        z_v = nd[0]
        if excise_poles and a_val == 3:
            if (c_val == 1 and z_v == all_ones_z) or (c_val == -1 and z_v in NEG1_POLES):
                return False
        return is_orbit_aperiodic_int(a_val, c_val, z_v, eff_l)

    aper = tuple(filter(_keep_aper, leaves))
    aper_z = tuple(map(lambda nd: nd[0], aper))
    aper_x = tuple(map(lambda nd: nd[1], aper))
    aper_m = tuple(map(lambda nd: nd[2], aper))
    low_cut = 1 << max(0, eff_l - 2)
    low_aper_z = tuple(filter(lambda z: z < low_cut, aper_z))
    covered_weight = sum(map(lambda td: td[1] * (1 << (eff_l - td[0])), enumerate(exit_counts)))
    total_mod = 1 << eff_l
    return {
        "a_val": a_val, "c_val": c_val, "horizon_l": eff_l,
        "raw_z": raw_z, "raw_x": raw_x, "raw_m": raw_m,
        "aper_z": aper_z, "aper_x": aper_x, "aper_m": aper_m, "low_aper_z": low_aper_z,
        "exit_counts_by_depth": tuple(exit_counts), "exit_classes_compact": tuple(exit_compact),
        "partition_ok": (covered_weight + len(raw_z)) == total_mod,
        "free_depths": tuple(filter(lambda t: exit_counts[t] == 0, range(1, eff_l + 1))),
        "covered_density_exact": Fraction(covered_weight, total_mod),
    }


def _deduplicate_congruence_classes(
    classes: Sequence[Tuple[int, int]], prime_base: int,
) -> Tuple[Tuple[int, int], ...]:
    ordered = sorted(set(classes), key=lambda rm: (rm[1], rm[0]))
    kept: List[Tuple[int, int]] = []
    kept_set: set = set()

    def _check_one(_u: None, rm: Tuple[int, int]) -> None:
        r_v, m_v = rm

        def _ancestor(acc: Tuple[int, bool], _i: int) -> Tuple[int, bool]:
            cur_m, hit = acc
            if hit or cur_m <= 1 or (cur_m % prime_base) != 0:
                return acc
            par_m = cur_m // prime_base
            return (par_m, (r_v % par_m, par_m) in kept_set)

        if not bool(reduce(_ancestor, range(m_v.bit_length() + 1), (m_v, False))[1]):
            kept.append((r_v, m_v))
            kept_set.add((r_v, m_v))
        return None

    reduce(_check_one, ordered, None)
    return tuple(kept)


@lru_cache(maxsize=64)
def build_backward_coalescence_classes(
    a_val: int, c_val: int, max_b: int = 3,
) -> Tuple[Tuple[int, int], ...]:
    """Enumerate minimal non-redundant backward coalescence classes `r_a(u) mod a^m` (`m <= max_b`)."""
    s_max = int(max_b * math.log2(float(a_val))) + 1
    pow_a = _pow_table(a_val, max_b + 2)
    collected: List[Tuple[int, int]] = []

    def _expand(nodes: Tuple[Tuple[int, int], ...], s_idx: int) -> Tuple[Tuple[int, int], ...]:
        next_s, p2_s, p2_shift = s_idx + 1, 1 << (s_idx + 1), 1 << s_idx
        surv: List[Tuple[int, int]] = []

        def _visit(_u: None, nd: Tuple[int, int]) -> None:
            m_cur, wc_cur = nd
            if 1 <= m_cur <= max_b and pow_a[m_cur] > p2_s:
                mod_a = pow_a[m_cur]
                collected.append(((c_val * pow(2, -next_s, mod_a) * wc_cur) % mod_a, mod_a))
                surv.append((m_cur, wc_cur))
            m1 = m_cur + 1
            if m1 <= max_b and pow_a[m1] > p2_s:
                wc1, mod_a = a_val * wc_cur + p2_shift, pow_a[m1]
                collected.append(((c_val * pow(2, -next_s, mod_a) * wc1) % mod_a, mod_a))
                surv.append((m1, wc1))
            return None

        reduce(_visit, nodes, None)
        return tuple(surv)

    reduce(_expand, range(s_max), ((0, 0),))
    return _deduplicate_congruence_classes(collected, a_val)


def verify_first_mixed_zero_mod3_coalescence(c_val: int = 1) -> Dict[str, object]:
    """Verify the mixed coalescence identity `27*x + 11*c == 32*y` covering `0 mod 3`."""
    def _wc_step(acc: Tuple[int, int], item: Tuple[int, int]) -> Tuple[int, int]:
        return (3 * acc[0] + (1 << item[0]), acc[1] + 1) if item[1] else acc

    cw, mw = reduce(_wc_step, enumerate((1, 1, 1, 1, 0, 0)), (0, 0))
    cu, mu = reduce(_wc_step, enumerate((1,)), (0, 0))
    x_alg, y_alg = 15 * c_val, 13 * c_val
    t_steps = reduce(lambda v, _i: ((3 * v + c_val) // 2) if (v & 1) else (v // 2), range(6), x_alg)
    t_u = ((3 * y_alg + c_val) // 2) if (y_alg & 1) else (y_alg // 2)
    return {
        "c_val": c_val, "cw": cw, "mw": mw, "cu": cu, "mu": mu,
        "x_alg": x_alg, "y_alg": y_alg, "x_mod3": x_alg % 3,
        "y_lt_x_pos_c": (y_alg < x_alg) if c_val > 0 else (y_alg > x_alg),
        "eq_ok": (27 * x_alg + 11 * c_val) == (32 * y_alg),
        "scale_ok": ((3 ** mw) * x_alg + c_val * cw) == (32 * ((3 ** mu) * y_alg + c_val * cu)),
        "dyn_match_ok": (t_steps == t_u), "t_val": t_steps,
        "x_pos_test_mod64": (15 * c_val) % 64,
    }


@lru_cache(maxsize=64)
def exact_stopping_vs_coeff_stopping(a_val: int, c_val: int, horizon_l: int) -> Dict[str, object]:
    """Compare finite-height stopping `sigma <= L` vs. coefficient stopping `tau <= L` on odd `x < 2^L`."""
    eff_l = min(14, max(2, int(horizon_l)))
    pow_a = _pow_table(a_val, eff_l + 2)
    limit = 1 << eff_l

    def _classify(x0: int) -> int:
        def _step(acc: Tuple[int, int, bool, bool], t_idx: int) -> Tuple[int, int, bool, bool]:
            cur, mc, sig_ok, tau_ok = acc
            if sig_ok and tau_ok:
                return acc
            odd = cur & 1
            nxt = ((a_val * cur + c_val) >> 1) if odd else (cur >> 1)
            m_nxt = mc + odd
            return (nxt, m_nxt, sig_ok or (nxt < x0), tau_ok or (pow_a[m_nxt] < (1 << (t_idx + 1))))

        _, _, sig_ok, tau_ok = reduce(_step, range(eff_l), (x0, 0, False, False))
        return (2 if sig_ok else 0) + (1 if tau_ok else 0)

    counts = Counter(map(_classify, range(1, limit, 2)))
    n_odd = limit >> 1
    return {
        "a_val": a_val, "c_val": c_val, "horizon_l": eff_l, "n_odd": n_odd,
        "both_stop": counts[3], "sigma_only": counts[2], "tau_only": counts[1], "neither_stop": counts[0],
        "sigma_stop_frac": (counts[3] + counts[2]) / float(n_odd) if n_odd else 0.0,
        "tau_stop_frac": (counts[3] + counts[1]) / float(n_odd) if n_odd else 0.0,
        "discord_frac": (counts[2] + counts[1]) / float(n_odd) if n_odd else 0.0,
    }


def sample_ballot2_random_survivors(
    a_ctrl: int, valid_z_mod_2a: Tuple[int, ...], horizon_l: int, count: int, seed: int,
) -> Tuple[int, ...]:
    """Sample `count` distinct integers uniformly from `{x in [1, 2^L) : x mod 2^a in Z_a}`."""
    mod_2a, k_val = 1 << a_ctrl, len(valid_z_mod_2a)
    if k_val == 0 or count <= 0:
        return ()
    total_pool = k_val * (1 << max(0, horizon_l - a_ctrl))
    idxs = random.Random(seed).sample(range(total_pool), min(count, total_pool))
    return tuple(map(lambda idx: valid_z_mod_2a[idx % k_val] + (idx // k_val) * mod_2a, idxs))


def sample_matched_modulus_random_cover(
    moduli: Sequence[int], modulus_m: int, seed: int,
) -> Tuple[Tuple[int, int], ...]:
    """Draw uniform random residues `r_i in [0, m_i)` for a matched multiset of moduli."""
    rng = random.Random(seed)
    return tuple(map(lambda m_i: (rng.randrange(m_i), m_i) if m_i > 0 and (modulus_m % m_i == 0) else (0, max(1, m_i)), moduli))


def choose_critical_mixed_modulus(n_items: int, a_val: int, p_val: int, horizon_l: int) -> Tuple[int, int, int]:
    """Select `(a_exp, b_exp, M = 2^a * 3^b * p)` keeping active slot load near `O(1)`."""
    a_cands = tuple(range(2, max(2, min(horizon_l, 7)) + 1))
    b_cands = (1, 2) if p_val >= 11 else (1, 2, 3)
    target = float(max(n_items, 1))

    def _score(pair: Tuple[int, int]) -> Tuple[float, int, int]:
        a_e, b_e = pair
        mod_m = (1 << a_e) * (3 ** b_e) * p_val
        if mod_m > 12000:
            return (1e9, a_e, b_e)
        z_cnt = len(build_strict_ballot_and_stopping_system(a_val, 1, a_e, excise_poles=False)["raw_z"])  # type: ignore[arg-type]
        return (abs(math.log(float(max(1, z_cnt * (3 ** b_e) * p_val)) / target)), a_e, b_e)

    best_a, best_b = min(product(a_cands, b_cands), key=_score)
    return (best_a, best_b, (1 << best_a) * (3 ** best_b) * p_val)


def _stage_metrics_exact(n_surv_prev: int, empty_counts: Sequence[int], q_factor: int) -> Dict[str, object]:
    if n_surv_prev <= 0:
        return {
            "mean_alpha": Fraction(1), "max_alpha": Fraction(1), "wipeout_frac": Fraction(1),
            "var_alpha": Fraction(0), "m2_ratio_str": "INF", "mu_float": float("inf"),
        }
    alphas = tuple(map(lambda cnt: Fraction(cnt, q_factor), empty_counts))
    mean_a = sum(alphas, Fraction(0)) / n_surv_prev
    max_a = max(alphas)
    wipe_frac = Fraction(sum(map(lambda cnt: 1 if cnt == q_factor else 0, empty_counts)), n_surv_prev)
    sum_sq = sum(map(lambda a: a * a, alphas), Fraction(0)) / n_surv_prev
    var_a = sum_sq - mean_a * mean_a
    denom = (Fraction(1) - mean_a) * (Fraction(1) - mean_a)
    if denom == 0:
        return {
            "mean_alpha": mean_a, "max_alpha": max_a, "wipeout_frac": wipe_frac,
            "var_alpha": var_a, "m2_ratio_str": "INF", "mu_float": float("inf"),
        }
    return {
        "mean_alpha": mean_a, "max_alpha": max_a, "wipeout_frac": wipe_frac,
        "var_alpha": var_a, "m2_ratio_str": _fmt_frac(sum_sq / denom), "mu_float": float(var_a / denom),
    }


def compute_bbmst_stage_distortion(
    residues_present: Sequence[int], a_exp: int, b_exp: int, p_val: int,
    prime_order: Tuple[str, str, str] = ("2", "3", "p"),
    valid_2a_support: Optional[Tuple[int, ...]] = None,
) -> Dict[str, object]:
    """Compute exact `Fraction` 3-stage BBMST distortion, Erdos-Hough `D_EH`, and odd-factor TV."""
    q_map = {"2": 1 << a_exp, "3": 3 ** b_exp, "p": p_val}
    q1, q2, q3 = q_map[prime_order[0]], q_map[prime_order[1]], q_map[prime_order[2]]
    mod_m = q1 * q2 * q3
    occ = set(map(lambda r: r % mod_m, residues_present))
    n_empty = mod_m - len(occ)
    fib1: Dict[int, set] = {}
    fib2: Dict[Tuple[int, int], set] = {}

    def _index(_u: None, r_m: int) -> None:
        r1, r2, r3 = r_m % q1, r_m % q2, r_m % q3
        fib1.setdefault(r1, set()).add(r2)
        fib2.setdefault((r1, r2), set()).add(r3)
        return None

    reduce(_index, occ, None)
    stages = (
        _stage_metrics_exact(1, (q1 - len(fib1),), q1),
        _stage_metrics_exact(len(fib1), tuple(map(lambda s: q2 - len(s), fib1.values())), q2),
        _stage_metrics_exact(len(fib2), tuple(map(lambda s: q3 - len(s), fib2.values())), q3),
    )
    cum_mu = reduce(lambda acc, st: acc * (1.0 + float(st["mu_float"])), stages, 1.0)  # type: ignore[arg-type]
    prod_surv = reduce(lambda acc, st: acc * (Fraction(1) - st["mean_alpha"]), stages, Fraction(1))  # type: ignore[arg-type]
    empty_frac = Fraction(n_empty, mod_m)
    d_eh = float(empty_frac) / max(1e-15, float(Fraction(1) - prod_surv)) if prod_surv < 1 else 0.0

    mod_odd, mod_2a, n_tot = (3 ** b_exp) * p_val, 1 << a_exp, len(residues_present)
    odd_cnt = Counter(map(lambda r: r % mod_odd, residues_present))
    tv_uncond = (
        0.5 * sum(map(lambda r: abs((odd_cnt.get(r, 0) / float(n_tot)) - (1.0 / float(mod_odd))), range(mod_odd)))
        if n_tot > 0 else 1.0
    )
    by_2a: Dict[int, Counter] = {}
    reduce(lambda _u, r: by_2a.setdefault(r % mod_2a, Counter()).__setitem__(r % mod_odd, by_2a.setdefault(r % mod_2a, Counter()).get(r % mod_odd, 0) + 1), residues_present, None)
    sup_2a = valid_2a_support if valid_2a_support is not None else tuple(by_2a.keys())

    def _fiber_tv(r2: int) -> float:
        cnt = by_2a.get(r2)
        if not cnt:
            return 1.0
        tot = float(sum(cnt.values()))
        return 0.5 * sum(map(lambda r: abs((cnt.get(r, 0) / tot) - (1.0 / float(mod_odd))), range(mod_odd)))

    tv_cond = (sum(map(_fiber_tv, sup_2a)) / float(len(sup_2a))) if sup_2a else 1.0
    return {
        "modulus_m": mod_m, "prime_order": prime_order, "n_occ": len(occ), "n_empty": n_empty,
        "covered_frac": float(empty_frac), "covered_frac_exact": _fmt_frac(empty_frac),
        "stage_mean_alphas": tuple(map(lambda st: float(st["mean_alpha"]), stages)),  # type: ignore[arg-type]
        "stage_max_alphas": tuple(map(lambda st: float(st["max_alpha"]), stages)),  # type: ignore[arg-type]
        "stage_wipeout_fracs": tuple(map(lambda st: float(st["wipeout_frac"]), stages)),  # type: ignore[arg-type]
        "stage_m2_strs": tuple(map(lambda st: str(st["m2_ratio_str"]), stages)),
        "cum_bbmst_factor": cum_mu, "d_eh": d_eh, "tv_odd_uncond": tv_uncond, "tv_odd_cond_2a": tv_cond,
        "max_alpha_overall": max(map(lambda st: float(st["max_alpha"]), stages)),  # type: ignore[arg-type]
        "wipeout_any": any(map(lambda st: float(st["wipeout_frac"]) > 0.0, stages)),  # type: ignore[arg-type]
    }


def extract_prime_implicant_cover(
    empty_mask: Tuple[bool, ...], a_exp: int, b_exp: int, p_val: int,
) -> Dict[str, object]:
    """Extract canonical prime implicants and an exact irredundant cover of `E subset Z/MZ`."""
    mod_m = (1 << a_exp) * (3 ** b_exp) * p_val
    divs = tuple(sorted(map(lambda ijk: (1 << ijk[0]) * (3 ** ijk[1]) * (p_val if ijk[2] else 1), product(range(a_exp + 1), range(b_exp + 1), (0, 1)))))
    prime_factors = (2, 3, p_val)
    empty_bits = _empty_bits_from_mask(empty_mask)
    valid_by_d: Dict[int, Tuple[bool, ...]] = {mod_m: tuple(empty_mask)}

    def _fill_d(_u: None, d_val: int) -> None:
        q_opt = next(filter(lambda q: ((mod_m // d_val) % q) == 0, prime_factors))
        cv = valid_by_d[d_val * q_opt]
        valid_by_d[d_val] = tuple(map(lambda r: all(map(lambda k: cv[r + k * d_val], range(q_opt))), range(d_val)))
        return None

    reduce(_fill_d, reversed(divs[:-1]), None)
    pi_by_d: Dict[int, Tuple[int, ...]] = {}
    pi_list: List[Tuple[int, int]] = []

    def _collect_pi(_u: None, d_val: int) -> None:
        cur_v = valid_by_d[d_val]
        sub_c = tuple(map(lambda q: (d_val // q, valid_by_d[d_val // q]), filter(lambda q: (d_val % q) == 0, prime_factors)))
        pis = tuple(filter(lambda r: cur_v[r] and not any(map(lambda sv: sv[1][r % sv[0]], sub_c)), range(d_val)))
        pi_by_d[d_val] = pis
        reduce(lambda _u2, r: pi_list.append((r, d_val)), pis, None)
        return None

    reduce(_collect_pi, divs, None)
    pi_sorted = sorted(pi_list, key=lambda rm: (rm[1], rm[0]))
    mask_cache = dict(map(lambda rm: (rm, _class_mask_int(rm[0], rm[1], mod_m)), pi_sorted))

    def _greedy(acc: Tuple[Tuple[Tuple[int, int], ...], int], rm: Tuple[int, int]) -> Tuple[Tuple[Tuple[int, int], ...], int]:
        if acc[1] == empty_bits or (mask_cache[rm] & ~acc[1]) == 0:
            return acc
        return (acc[0] + (rm,), acc[1] | mask_cache[rm])

    chosen_raw, _cov = reduce(_greedy, pi_sorted, ((), 0))
    rev_chosen = tuple(reversed(chosen_raw))

    def _prune(acc: Tuple[Tuple[int, int], ...], idx: int) -> Tuple[Tuple[int, int], ...]:
        other_cov = reduce(lambda m_acc, kv: m_acc if (kv[0] == idx or kv[1][1] == 0) else (m_acc | mask_cache[kv[1]]), enumerate(acc), 0)
        return (acc[:idx] + ((0, 0),) + acc[idx + 1:]) if other_cov == empty_bits else acc

    irred_cover = tuple(reversed(tuple(filter(lambda rm: rm[1] > 0, reduce(_prune, range(len(rev_chosen)), rev_chosen)))))
    final_cov = reduce(lambda m_acc, rm: m_acc | mask_cache[rm], irred_cover, 0)
    return {
        "modulus_m": mod_m, "empty_count": sum(map(int, empty_mask)), "empty_bits": empty_bits,
        "n_prime_implicants": len(pi_list), "pi_by_d": pi_by_d, "irredundant_cover": irred_cover,
        "k_irred": len(irred_cover), "cover_exact_viols": 0 if final_cov == empty_bits else 1,
    }


def audit_korec_znam_constraints(
    cover_classes: Sequence[Tuple[int, int]], a_exp: int, b_exp: int, p_val: int, empty_count: int,
) -> Dict[str, object]:
    """Audit Korec-Znam `f_KZ`, prime-power multiplicities, reciprocal excess, & min non-dyadic mod."""
    mod_m = (1 << a_exp) * (3 ** b_exp) * p_val
    f_kz = a_exp + 2 * b_exp + (p_val - 1)
    moduli = tuple(map(lambda rm: rm[1], cover_classes))
    sigma_sum = sum(map(lambda m: Fraction(1, m), moduli), Fraction(0))
    nd_mods = tuple(filter(lambda m: (m & (m - 1)) != 0, moduli))
    lcm_mod = reduce(lambda a, b: (a * b) // math.gcd(a, b), moduli, 1) if moduli else 1
    p2_full, p3_full = 1 << a_exp, 3 ** b_exp
    n_2a = sum(map(lambda m: 1 if (m % p2_full) == 0 else 0, moduli))
    n_3b = sum(map(lambda m: 1 if (m % p3_full) == 0 else 0, moduli))
    n_p = sum(map(lambda m: 1 if (m % p_val) == 0 else 0, moduli))

    def _max_q(q_v: int) -> int:
        return reduce(lambda cur, _i: (cur * q_v) if (lcm_mod % (cur * q_v) == 0) else cur, range(lcm_mod.bit_length() + 1), 1)

    full_ok = True
    if empty_count == mod_m:
        q2_m, q3_m, qp_m = _max_q(2), _max_q(3), _max_q(p_val)
        c2 = sum(map(lambda m: 1 if (m % q2_m) == 0 else 0, moduli)) if q2_m > 1 else 2
        c3 = sum(map(lambda m: 1 if (m % q3_m) == 0 else 0, moduli)) if q3_m > 1 else 3
        cp = sum(map(lambda m: 1 if (m % qp_m) == 0 else 0, moduli)) if qp_m > 1 else p_val
        full_ok = (sigma_sum >= 1) and (c2 >= 2) and (c3 >= 3) and (cp >= p_val)
    return {
        "modulus_m": mod_m, "f_kz": f_kz, "k_irred": len(cover_classes),
        "kz_ratio": len(cover_classes) / float(1 + f_kz),
        "sigma_sum_exact": _fmt_frac(sigma_sum), "sigma_sum_float": float(sigma_sum),
        "sigma_excess_float": float(sigma_sum - Fraction(empty_count, mod_m)),
        "min_non_dyadic_mod": min(nd_mods) if nd_mods else 0,
        "n_2a": n_2a, "n_3b": n_3b, "n_p": n_p,
        "mult_2a_ratio": n_2a / 2.0, "mult_3b_ratio": n_3b / 3.0, "mult_p_ratio": n_p / float(p_val),
        "kz_full_cover_ok": full_ok,
    }


def compute_distinct_modulus_packing(
    empty_mask: Tuple[bool, ...], pi_by_d: Dict[int, Tuple[int, ...]],
    a_exp: int, b_exp: int, p_val: int,
) -> Dict[str, object]:
    """Pack at most ONE residue class per distinct non-dyadic divisor `d | M` into residual `E_res`."""
    mod_m = (1 << a_exp) * (3 ** b_exp) * p_val
    empty_bits, empty_cnt = _empty_bits_from_mask(empty_mask), sum(map(int, empty_mask))
    dyadic_cov = reduce(
        lambda acc, kv: acc | reduce(lambda a2, r: a2 | _class_mask_int(r, kv[0], mod_m), kv[1], 0),
        filter(lambda kv: (kv[0] & (kv[0] - 1)) == 0, pi_by_d.items()), 0,
    )
    res_bits = empty_bits & ~dyadic_cov
    res_cnt = bin(res_bits).count("1") if res_bits else 0
    nd_divs = tuple(sorted(filter(lambda d: ((d & (d - 1)) != 0) and len(pi_by_d.get(d, ())) > 0, pi_by_d.keys())))

    def _pick(acc: Tuple[int, Tuple[Tuple[int, int], ...]], d_val: int) -> Tuple[int, Tuple[Tuple[int, int], ...]]:
        uncov, picks = acc
        if uncov == 0:
            return acc
        scored = map(lambda r: (bin(_class_mask_int(r, d_val, mod_m) & uncov).count("1"), r, _class_mask_int(r, d_val, mod_m)), pi_by_d[d_val])
        best_gain, best_r, best_mask = max(scored, key=lambda t: (t[0], -t[1]))
        return (uncov & ~best_mask, picks + ((best_r, d_val),)) if best_gain > 0 else acc

    rem_bits, picks = reduce(_pick, nd_divs, (res_bits, ()))
    rem_cnt = bin(rem_bits).count("1") if rem_bits else 0
    covered_res = res_cnt - rem_cnt
    return {
        "empty_count": empty_cnt, "res_count": res_cnt, "covered_res": covered_res,
        "rho_dist_res": (covered_res / float(res_cnt)) if res_cnt > 0 else 1.0,
        "rho_dist_total": ((empty_cnt - rem_cnt) / float(empty_cnt)) if empty_cnt > 0 else 1.0,
        "n_distinct_mods_used": len(picks),
        "min_distinct_mod": min(map(lambda rm: rm[1], picks)) if picks else 0,
    }


# APAF Bioinformatics | covering_system_ops.py | Approved | 2026-12-22
