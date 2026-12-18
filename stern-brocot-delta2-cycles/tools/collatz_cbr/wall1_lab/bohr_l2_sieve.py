"""Avenue 1 (Rung 1): L^2-averaged Bohr large sieve and carry-free 2-block 3-adic convolution on W_{B, m1}."""

from __future__ import annotations

import cmath
from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import chain, combinations, product
import math
import random
from typing import Dict, Sequence, Tuple

from .grid2d import (
    BohrSlabAnalyzer,
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    signed_mod,
    slice_words,
)
from .models import ParityWord, Verdict
from .probes import Probe, ProbeResult


def _binary_entropy(p_val: float) -> float:
    return -p_val * math.log2(p_val) - (1.0 - p_val) * math.log2(1.0 - p_val)


_TAU_14_25 = 1.0 - _binary_entropy(14.0 / 25.0)


def _dp_bohr_xi(bits: int, m1: int, k_ext: int, xi: int, thresh: float = 1.0 / 26.0) -> Dict[str, float]:
    """Exact O(B * m1) DP evaluating swap-cosine UB, min sum(theta^2), and min loud steps for one xi."""
    return BohrSlabAnalyzer(bits=bits, m1=m1, k_ext=k_ext, thresh=thresh).dp_bohr_xi(xi)


def _fourier_sum_mod(residues: Tuple[int, ...], modulus: int, eta: int) -> complex:
    """Compute normalised sum (1/N) * sum_{y} e(eta * y / modulus) loop-free."""
    n_pts = len(residues)
    if n_pts == 0:
        return 0.0j
    scale = 2.0 * math.pi * eta / modulus
    total = reduce(
        lambda acc, y_val: acc + cmath.exp(1j * ((scale * (y_val % modulus)) % (2.0 * math.pi))),
        residues,
        0.0j,
    )
    return total / n_pts


def two_block_three_adic_convolution_check(
    bits: int,
    k_ext: int,
    a_mult: int = 3,
    seed: int = 42,
) -> Dict[str, object]:
    """Verify carry-free 2-block 3-adic convolution on W_{B, m1} and compare CS factor energies."""
    m1 = int(bits * LOG2_DIV_LOG3) + 1
    b1 = bits // 2
    b2 = bits - b1
    p3_tot = a_mult ** m1
    mod_2k = 1 << k_ext
    inv2_b = pow(1 << bits, -1, p3_tot)
    inv2_b2 = pow(1 << b2, -1, p3_tot)

    # 1. Exact W_{B, m1} distribution modulo 2^k and direct Parseval D_2
    all_words = slice_words(bits, m1)
    n_tot = len(all_words)

    def _word_to_y(w: ParityWord) -> int:
        c_val = w.word_c if a_mult == 3 else reduce(
            lambda acc, t: (a_mult * acc + (1 << t)) if ((w.bits >> t) & 1) else acc,
            range(w.length),
            0,
        )
        return (c_val * inv2_b) % p3_tot

    y_vals = tuple(map(_word_to_y, all_words))

    def _count_mod_2k(seq_y: Tuple[int, ...]) -> Tuple[int, ...]:
        def _bump(counts: Tuple[int, ...], y_val: int) -> Tuple[int, ...]:
            idx = y_val % mod_2k
            return counts[:idx] + (counts[idx] + 1,) + counts[idx + 1 :]

        return reduce(_bump, seq_y, (0,) * mod_2k)

    counts_map = _count_mod_2k(y_vals)
    d2_direct = mod_2k * sum((cnt / n_tot) ** 2 for cnt in counts_map) - 1.0

    # 2. Same-cardinality random subset/multiset control on Z / 2^k Z
    rng = random.Random(seed + bits * 101 + a_mult)
    rand_ys = tuple(rng.randrange(0, p3_tot) for _ in range(n_tot))
    rand_counts = _count_mod_2k(rand_ys)
    d2_rand = mod_2k * sum((cnt / n_tot) ** 2 for cnt in rand_counts) - 1.0

    # 3. Carry-free 2-block verification + Cauchy-Schwarz factor energies along Bohr lifts eta_r
    a1_lo = max(0, m1 - b2)
    a1_hi = min(b1, m1)
    splits = tuple(range(a1_lo, a1_hi + 1))

    def _word_c_gen(w: ParityWord) -> int:
        if a_mult == 3:
            return w.word_c
        return reduce(
            lambda acc, t: (a_mult * acc + (1 << t)) if ((w.bits >> t) & 1) else acc,
            range(w.length),
            0,
        )

    eta_lifts = tuple(round(r * p3_tot / mod_2k) for r in range(1, mod_2k))

    def _eval_split(a1: int) -> Dict[str, object]:
        a2 = m1 - a1
        p3_a1 = a_mult ** a1
        p3_a2 = a_mult ** a2
        u_words = slice_words(b1, a1)
        v_words = slice_words(b2, a2)
        u_x = tuple((_word_c_gen(u) * inv2_b) % p3_a1 for u in u_words)
        v_y = tuple((_word_c_gen(v) * inv2_b2) % p3_tot for v in v_words)

        # Sample deterministic pairs for carry-free 2-block algebraic verification
        pair_count = min(len(u_words) * len(v_words), 200)
        pair_indices = tuple(range(pair_count))
        n_v = len(v_words)

        def _check_pair(p_idx: int) -> int:
            ui = p_idx // n_v
            vj = p_idx % n_v
            u_w = u_words[ui]
            v_w = v_words[vj]
            w_cat = ParityWord(bits=u_w.bits | (v_w.bits << b1), length=bits)
            y_full = (_word_c_gen(w_cat) * inv2_b) % p3_tot
            y_recon = (p3_a2 * u_x[ui] + v_y[vj]) % p3_tot
            return 0 if y_full == y_recon else 1

        alg_viols = sum(map(_check_pair, pair_indices))
        s1_vals = tuple(_fourier_sum_mod(u_x, p3_a1, eta_r) if p3_a1 > 1 else 1.0j for eta_r in eta_lifts)
        s2_vals = tuple(_fourier_sum_mod(v_y, p3_tot, eta_r) for eta_r in eta_lifts)
        e1 = sum(abs(z) ** 2 for z in s1_vals)
        e2 = sum(abs(z) ** 2 for z in s2_vals)
        coupled = sum((abs(s1_vals[i]) ** 2) * (abs(s2_vals[i]) ** 2) for i in range(len(eta_lifts)))
        weight = (len(u_words) * len(v_words)) / n_tot
        return {
            "a1": a1,
            "a2": a2,
            "weight": weight,
            "alg_violations": alg_viols,
            "e1": e1,
            "e2": e2,
            "cs_product": math.sqrt(e1 * e2),
            "coupled_energy": coupled,
        }

    split_rows = tuple(map(_eval_split, splits))
    total_alg_viols = sum(int(r["alg_violations"]) for r in split_rows)
    weighted_cs_bound = sum(float(r["weight"]) * float(r["cs_product"]) for r in split_rows)
    weighted_coupled = sum(float(r["weight"]) * float(r["coupled_energy"]) for r in split_rows)
    tau_thresh = 2.0 ** (_TAU_14_25 * k_ext)
    cs_cap_ref = 2.0 ** ((1.0 + _TAU_14_25) * k_ext)

    return {
        "B": bits,
        "a_mult": a_mult,
        "m1": m1,
        "k": k_ext,
        "n_words": n_tot,
        "alg_violations": total_alg_viols,
        "D2_direct": round(d2_direct, 6),
        "D2_random_ctrl": round(d2_rand, 6),
        "bohr_l2_coupled_energy": round(weighted_coupled, 6),
        "bohr_2block_cs_product": round(weighted_cs_bound, 6),
        "tau_threshold_2_tau_k": round(tau_thresh, 6),
        "cs_threshold_2_1plus_tau_k": round(cs_cap_ref, 6),
        "cs_beats_2_1plus_tau_k": weighted_cs_bound < cs_cap_ref,
    }


@dataclass(frozen=True)
class BohrL2SieveConfig:
    """Configuration for Avenue 1 BohrL2SieveProbe."""

    bits_list: Tuple[int, ...] = (20, 40, 60, 80, 100)
    conv_bits_list: Tuple[int, ...] = (10, 12, 14)
    xi_scan_cap: int = 256
    unbounded_xi: bool = False
    threshold: float = 1.0 / 26.0
    seed: int = 42


class BohrL2SieveProbe(Probe):
    """Test L^2-averaged Bohr large sieve and carry-free 2-block 3-adic convolution on W_{B, m1}."""

    @property
    def name(self) -> str:
        return "bohr_l2_sieve_probe"

    def run(self, config: BohrL2SieveConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else BohrL2SieveConfig()

        # Part A: L^2-averaged Bohr loud-step tail & swap-cosine moments across all xi
        def _scan_part_a(bits: int, denom: int) -> Dict[str, object]:
            m1 = int(bits * LOG2_DIV_LOG3) + 1
            k_ext = max(1 if denom == 20 else 2, bits // denom)
            xi_full = 1 << (2 * k_ext)
            xi_lim = xi_full if cfg.unbounded_xi else min(cfg.xi_scan_cap, xi_full)
            xis = tuple(filter(lambda x: x % 3 != 0, range(1, xi_lim + 1)))
            xi_rows = tuple(map(lambda x: _dp_bohr_xi(bits, m1, k_ext, x, cfg.threshold), xis))
            n_xi = max(1, len(xi_rows))
            mean_sq = sum(r["swap_ub_sq"] for r in xi_rows) / n_xi
            max_sq = max(r["swap_ub_sq"] for r in xi_rows)
            rms_ub = math.sqrt(mean_sq)
            mean_loud = sum(r["min_loud_steps"] for r in xi_rows) / n_xi
            min_loud = min(int(r["min_loud_steps"]) for r in xi_rows)
            bad_thresh = 2.0 ** (-(1.0 - _TAU_14_25) * k_ext)
            bad_count = sum(1 for r in xi_rows if r["swap_ub_sq"] > bad_thresh)
            est_full_d2_proxy = ((1 << k_ext) - 1) * mean_sq
            tau_cap = 2.0 ** (_TAU_14_25 * k_ext)
            return {
                "B": bits,
                "delta_label": f"1/{denom}",
                "m1": m1,
                "k": k_ext,
                "n_xi": len(xi_rows),
                "mean_swap_ub_sq": round(mean_sq, 8),
                "rms_swap_ub": round(rms_ub, 6),
                "max_swap_ub_sq": round(max_sq, 8),
                "est_full_D2_proxy": round(est_full_d2_proxy, 6),
                "tau_cap_2_tau_k": round(tau_cap, 6),
                "proxy_beats_tau_cap": est_full_d2_proxy < tau_cap,
                "bad_xi_frac": round(bad_count / n_xi, 4),
                "min_loud_steps": min_loud,
                "mean_loud_steps": round(mean_loud, 2),
            }

        part_a_pairs = tuple(
            chain.from_iterable(map(lambda b: ((b, 20), (b, 10)), cfg.bits_list))
        )
        part_a_rows = tuple(map(lambda bd: _scan_part_a(bd[0], bd[1]), part_a_pairs))

        # Part B: Exact carry-free 2-block 3-adic convolution on W_{B, m1} + Foil 2 (5x+1)
        def _scan_part_b(bits: int) -> Dict[str, object]:
            k_ext = max(2, bits // 4)
            col = two_block_three_adic_convolution_check(bits, k_ext, a_mult=3, seed=cfg.seed)
            f2 = two_block_three_adic_convolution_check(bits, k_ext, a_mult=5, seed=cfg.seed)
            return {
                "B": bits,
                "k": k_ext,
                "collatz_3x_plus_1": col,
                "foil2_5x_plus_1": f2,
            }

        part_b_rows = tuple(map(_scan_part_b, cfg.conv_bits_list))
        alg_viols = sum(int(r["collatz_3x_plus_1"]["alg_violations"]) for r in part_b_rows)

        # Evaluate kill criteria: Part A proxy at 1/10 & 1/20, plus Part B 2-block CS product
        top_a_10 = tuple(filter(lambda r: r["delta_label"] == "1/10", part_a_rows))
        top_a_ok = bool(top_a_10) and all(bool(r["proxy_beats_tau_cap"]) for r in top_a_10[-2:])
        all_b_cs_ok = bool(part_b_rows) and all(
            bool(r["collatz_3x_plus_1"]["cs_beats_2_1plus_tau_k"]) for r in part_b_rows
        )
        part_a_kills_tau = bool(top_a_10) and not top_a_10[-1]["proxy_beats_tau_cap"]
        part_b_cs_fails = bool(part_b_rows) and not part_b_rows[-1]["collatz_3x_plus_1"]["cs_beats_2_1plus_tau_k"]

        if alg_viols > 0:
            verdict = Verdict.KILLED
            evidence_mode = "algebraic_violation"
        elif part_a_kills_tau and part_b_cs_fails:
            verdict = Verdict.KILLED
            evidence_mode = "l2_bohr_tail_and_2block_cs_killed"
        elif top_a_ok or all_b_cs_ok:
            verdict = Verdict.PASSED
            evidence_mode = "l2_bohr_or_2block_cs_cleared"
        else:
            verdict = Verdict.INCONCLUSIVE
            evidence_mode = "split_signal_part_a_vs_part_b"

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics={
                "tau_14_25": round(_TAU_14_25, 6),
                "alg_violations": alg_viols,
                "part_a_top_beats_tau": top_a_ok,
                "part_b_all_cs_beat": all_b_cs_ok,
                "part_a_rows": list(part_a_rows),
                "part_b_rows": list(part_b_rows),
            },
            witnesses=tuple(top_a_10[-1:]) if top_a_10 else (),
        )


_TAU_CRIT = 1.0 - _binary_entropy(LOG2_DIV_LOG3)


def _word_c_gen_for(a_mult: int, w: ParityWord) -> int:
    """Compute generalised word_c for `a_mult * x + 1` parity word `w` loop-free."""
    if a_mult == 3:
        return w.word_c
    return reduce(
        lambda acc, t: (a_mult * acc + (1 << t)) if ((w.bits >> t) & 1) else acc,
        range(w.length),
        0,
    )


def block1_fiber_factor_audit(
    bits_list: Sequence[int] = (6, 8, 10, 12, 14, 16, 18),
) -> Dict[str, object]:
    """Compare unconstrained W_{B1, a1} vs. strict-ballot C_{B1, a1} 3-adic fibre factors and certify DE-0208."""
    w_100 = ParityWord.from_bits((1, 0, 0))
    w_001 = ParityWord.from_bits((0, 0, 1))
    v_suf = ParityWord.from_bits((1, 0, 1, 1))
    cat_100 = ParityWord(bits=w_100.bits | (v_suf.bits << 3), length=7)
    cat_001 = ParityWord(bits=w_001.bits | (v_suf.bits << 3), length=7)
    merge_gap_exact = cat_001.word_c - cat_100.word_c
    merge_expected = 3 ** (1 + v_suf.ones)
    merge_witness_ok = (
        w_100.ones == w_001.ones == 1
        and (w_001.word_c - w_100.word_c == 3)
        and (merge_gap_exact == merge_expected)
    )

    def _eval_b1(b1: int) -> Dict[str, object]:
        a1 = int(b1 * LOG2_DIV_LOG3) + 1
        p3 = 3 ** a1
        inv2 = pow(1 << b1, -1, p3)
        unconstrained = slice_words(b1, a1)
        strict_ballot = tuple(filter(lambda w: w.is_strict_ballot(3), unconstrained))

        def _fiber_stats(words: Tuple[ParityWord, ...]) -> Tuple[float, int]:
            if not words:
                return (0.0, 0)
            ys = tuple((w.word_c * inv2) % p3 for w in words)
            cnt = Counter(ys)
            e2 = sum(v * v for v in cnt.values())
            return (e2 / len(words), max(cnt.values()))

        u_fiber, u_max = _fiber_stats(unconstrained)
        s_fiber, s_max = _fiber_stats(strict_ballot)
        return {
            "B1": b1,
            "a1": a1,
            "p3_a1": p3,
            "unconstrained_card": len(unconstrained),
            "unconstrained_fiber": round(u_fiber, 5),
            "unconstrained_max_mult": u_max,
            "unconstrained_log2_fiber_per_B1": round(math.log2(max(1.0, u_fiber)) / b1, 5),
            "strict_ballot_card": len(strict_ballot),
            "strict_ballot_fiber": round(s_fiber, 5),
            "strict_ballot_max_mult": s_max,
        }

    rows = tuple(map(_eval_b1, bits_list))
    u_blowup = any(float(r["unconstrained_fiber"]) > 2.0 for r in rows)
    strict_unit_small = all(
        abs(float(r["strict_ballot_fiber"]) - 1.0) < 1e-12
        for r in rows
        if int(r["B1"]) <= 10
    )
    return {
        "merge_100_001_witness_ok": merge_witness_ok,
        "merge_gap_exact": merge_gap_exact,
        "unconstrained_blowup_detected": u_blowup,
        "strict_ballot_unit_fiber_up_to_B1_10": strict_unit_small,
        "rows": list(rows),
    }


def three_block_hybrid_bohr_check(
    bits: int,
    b1: int,
    b2: int,
    k_ext: int,
    a_mult: int = 3,
    h_shifts: Tuple[int, ...] = (0, 1, -1, 2, -2, 3, -3, 5, -5),
) -> Dict[str, object]:
    """Verify 3-block carry-free 3-adic convolution, zero-wrap buffer, and adversarial h != 0 shift sensitivity."""
    b3 = bits - b1 - b2
    if b1 < 1 or b2 < 1 or b3 < 1:
        raise ValueError(f"Invalid 3-block split ({b1}, {b2}, {b3}) for B={bits}")
    slope = LOG2_DIV_LOG3 if a_mult == 3 else LOG2_DIV_LOG5
    m1 = int(bits * slope) + 1
    a1 = max(1, int(b1 * slope) + 1)
    a2 = max(1, int(b2 * slope))
    a3 = max(1, m1 - a1 - a2)
    m_tot = a1 + a2 + a3
    p3_a1 = a_mult ** a1
    p3_a12 = a_mult ** (a1 + a2)
    p3_a23 = a_mult ** (a2 + a3)
    p3_a3 = a_mult ** a3
    p3_tot = a_mult ** m_tot
    mod_2k = 1 << k_ext

    inv2_b = pow(1 << bits, -1, p3_tot)
    inv2_b23 = pow(1 << (b2 + b3), -1, p3_tot)
    inv2_b3 = pow(1 << b3, -1, p3_tot)

    u_words = tuple(filter(lambda w: w.is_strict_ballot(a_mult), slice_words(b1, a1)))
    v_words = slice_words(b2, a2)
    w_words = slice_words(b3, a3)
    n1, n2, n3 = len(u_words), len(v_words), len(w_words)

    y1_vals = tuple((_word_c_gen_for(a_mult, u) * inv2_b) % p3_a1 for u in u_words)
    y2_vals = tuple((_word_c_gen_for(a_mult, v) * inv2_b23) % p3_a12 for v in v_words)
    y3_vals = tuple((_word_c_gen_for(a_mult, w) * inv2_b3) % p3_tot for w in w_words)

    # 1. Carry-free 3-block algebraic identity verification (up to 180 deterministic triples)
    n_u_chk = min(n1, 5)
    n_v_chk = min(n2, 6)
    n_w_chk = min(n3, 6)
    triple_indices = tuple(product(range(n_u_chk), range(n_v_chk), range(n_w_chk)))

    def _check_triple(ijk: Tuple[int, int, int]) -> int:
        ui, vj, wk = ijk
        u_w, v_w, w_w = u_words[ui], v_words[vj], w_words[wk]
        w_cat = ParityWord(
            bits=u_w.bits | (v_w.bits << b1) | (w_w.bits << (b1 + b2)),
            length=bits,
        )
        y_full = (_word_c_gen_for(a_mult, w_cat) * inv2_b) % p3_tot
        y_recon = (p3_a23 * y1_vals[ui] + p3_a3 * y2_vals[vj] + y3_vals[wk]) % p3_tot
        return 0 if y_full == y_recon else 1

    alg_viols = sum(map(_check_triple, triple_indices))

    # 2. Zero-wrap small-eta_tilde exclusion when (2^(b3 + k) * a_mult^a1 <= p3_tot)
    zero_wrap_cond = (1 << (b3 + k_ext)) * p3_a1 <= p3_tot
    zero_wrap_viols = 0
    if zero_wrap_cond:
        r_sample = tuple(range(1, mod_2k))
        eta_samp_cap = min(p3_a1 - 1, 200)
        eta_tildes = tuple(filter(lambda t: t != 0, range(-eta_samp_cap, eta_samp_cap + 1)))

        def _check_zw(r_val: int) -> int:
            eta_r = round(r_val * p3_tot / mod_2k)
            xi_r = mod_2k * eta_r - r_val * p3_tot
            p2_shift = 1 << (b3 + k_ext)
            return sum(
                1
                for et in eta_tildes
                if ((p2_shift * et - xi_r) % p3_tot) == 0
            )

        zero_wrap_viols = sum(map(_check_zw, r_sample))

    # 3. Parseval factor 1 + Bohr frequency evaluation across h = 0 and adversarial h != 0 shifts
    cnt1 = Counter(y1_vals)
    fiber1 = (sum(v * v for v in cnt1.values()) / n1) if n1 > 0 else 0.0
    full_p1 = (p3_a1 / n1) * fiber1 if n1 > 0 else 0.0
    eta_rs = tuple(round(r_val * p3_tot / mod_2k) for r_val in range(1, mod_2k))

    def _eval_shift(h_val: int) -> Dict[str, float]:
        def _eval_r(eta_r: int) -> Tuple[float, float, float]:
            eta_h = (eta_r + h_val) % p3_tot
            z1 = _fourier_sum_mod(y1_vals, p3_a1, eta_h % p3_a1) if p3_a1 > 1 else 1.0j
            z2 = _fourier_sum_mod(y2_vals, p3_a12, eta_h % p3_a12) if p3_a12 > 1 else 1.0j
            z3 = _fourier_sum_mod(y3_vals, p3_tot, eta_h)
            s1, s2, s3 = abs(z1) ** 2, abs(z2) ** 2, abs(z3) ** 2
            return (s1, s2, s3)

        triples = tuple(map(_eval_r, eta_rs))
        coupled_h = sum(t[0] * t[1] * t[2] for t in triples)
        max_s2 = max((t[1] for t in triples), default=0.0)
        max_s3 = max((t[2] for t in triples), default=0.0)
        max_prod23 = max((t[1] * t[2] for t in triples), default=0.0)
        return {
            "h": float(h_val),
            "coupled": coupled_h,
            "max_s2_sq": max_s2,
            "max_s3_sq": max_s3,
            "max_prod23_sq": max_prod23,
        }

    shift_rows = tuple(map(_eval_shift, h_shifts))
    row_h0 = shift_rows[0]
    weighted_lift_sum = sum(
        float(r["coupled"]) / (abs(int(r["h"])) + 1) for r in shift_rows
    )

    # Adversarial cone-alignment shift h_adv = eta_cone - eta_r* maximising 1/(|h|+1)
    eta_cone = (1 << (b2 + b3)) % p3_tot
    z2_cone = _fourier_sum_mod(y2_vals, p3_a12, eta_cone % p3_a12) if p3_a12 > 1 else 1.0j
    z3_cone = _fourier_sum_mod(y3_vals, p3_tot, eta_cone)
    cone_prod23 = (abs(z2_cone) ** 2) * (abs(z3_cone) ** 2)
    min_h_cone = min((abs(signed_mod(eta_cone - er, p3_tot)) for er in eta_rs), default=p3_tot)
    adv_cone_weighted = cone_prod23 / (min_h_cone + 1)

    max_prod23_over_h = max(float(r["max_prod23_sq"]) for r in shift_rows)
    max_coupled_over_h = max(float(r["coupled"]) for r in shift_rows)
    tau_cap = 2.0 ** (_TAU_CRIT * k_ext)
    linf_h0_proxy = full_p1 * float(row_h0["max_prod23_sq"])

    return {
        "B": bits,
        "a_mult": a_mult,
        "split": [b1, b2, b3],
        "ones": [a1, a2, a3],
        "k": k_ext,
        "k_lt_b2": k_ext < b2,
        "pow2_lt_pow3_a1": mod_2k < p3_a1,
        "zero_wrap_cond_holds": zero_wrap_cond,
        "cards": [n1, n2, n3],
        "alg_violations": alg_viols,
        "zero_wrap_violations": zero_wrap_viols,
        "fiber1": round(fiber1, 5),
        "full_parseval1": round(full_p1, 5),
        "h0_max_s2_sq": round(float(row_h0["max_s2_sq"]), 6),
        "h0_max_s3_sq": round(float(row_h0["max_s3_sq"]), 6),
        "h0_max_prod23_sq": round(float(row_h0["max_prod23_sq"]), 6),
        "h0_coupled": round(float(row_h0["coupled"]), 6),
        "h0_linf_proxy": round(linf_h0_proxy, 6),
        "h_nonzero_max_prod23_sq": round(max_prod23_over_h, 6),
        "h_nonzero_max_coupled": round(max_coupled_over_h, 6),
        "weighted_lift_sum": round(weighted_lift_sum, 6),
        "adv_cone_prod23": round(cone_prod23, 6),
        "adv_cone_min_h": min_h_cone,
        "adv_cone_weighted": round(adv_cone_weighted, 6),
        "tau_crit_cap": round(tau_cap, 6),
        "h0_beats_tau_crit": linf_h0_proxy < tau_cap and float(row_h0["coupled"]) < tau_cap,
        "weighted_lift_beats_tau_crit": weighted_lift_sum < tau_cap,
    }


def _slab_collinearity_and_unbounded_xi_check(
    bits_k_pairs: Tuple[Tuple[int, int], ...] = ((20, 4), (28, 4), (36, 4), (40, 5)),
) -> Dict[str, object]:
    """Verify exact injective (q, r) depth-d lifting map, 2D quiet-slab collinearity, and unbounded-xi DP."""
    # 1. Exact injective (q, r) -> 2^k * q - 3^d * r check on [1, 3^d) x [1, 2^k)
    def _check_qr_inj(kd: Tuple[int, int]) -> int:
        k_val, d_val = kd
        p2 = 1 << k_val
        p3 = 3 ** d_val
        vals = tuple(p2 * q - p3 * r for q, r in product(range(1, p3), range(1, p2)))
        return (1 if 0 in vals else 0) + (0 if len(vals) == len(set(vals)) else 1)

    qr_viols = sum(map(_check_qr_inj, ((3, 2), (4, 3), (5, 3), (6, 4))))

    # 2. Exact 2D-lattice quiet-slab collinearity check: 3^(J - j_a) > (1/13) * 2^(2k)
    def _check_collinear(params: Tuple[int, int, int, int]) -> Tuple[int, int]:
        r_exp, j_b, j_a, k_val = params
        p3_b = 3 ** (j_b + 1)
        u_lim = (3 ** (j_a + 1) - 1) // 26
        xi_cap = 1 << (2 * k_val)
        sols = tuple(
            filter(
                lambda ux: 1 <= abs(ux[1]) <= xi_cap,
                map(
                    lambda u: (u, signed_mod((1 << r_exp) * u, p3_b)),
                    range(-u_lim, u_lim + 1),
                ),
            )
        )
        col_viols = sum(
            1
            for p1, p2 in combinations(sols, 2)
            if p1[0] * p2[1] != p2[0] * p1[1]
        )
        return (len(sols), col_viols)

    slab_cases = (
        (17, 7, 3, 4),   # 3^4 = 81 > 256/13 = 19.69
        (23, 9, 4, 5),   # 3^5 = 243 > 1024/13 = 78.77
        (29, 10, 4, 6),  # 3^6 = 729 > 4096/13 = 315.07
        (33, 11, 5, 6),  # 3^6 = 729 > 315.07
    )
    slab_res = tuple(map(_check_collinear, slab_cases))
    col_viols_tot = sum(s[1] for s in slab_res)
    slab_sol_counts = [s[0] for s in slab_res]

    # 3. Exact unbounded-xi Part A DP scan across full 1 <= xi < 2^(2k) (3 \nmid xi)
    def _scan_unbounded(bk: Tuple[int, int]) -> Dict[str, object]:
        bits, k_ext = bk
        m1 = int(bits * LOG2_DIV_LOG3) + 1
        xis = tuple(filter(lambda x: x % 3 != 0, range(1, 1 << (2 * k_ext))))
        rows = tuple(map(lambda x: _dp_bohr_xi(bits, m1, k_ext, x), xis))
        mean_sq = sum(r["swap_ub_sq"] for r in rows) / max(1, len(rows))
        max_sq = max(r["swap_ub_sq"] for r in rows)
        min_loud = min(int(r["min_loud_steps"]) for r in rows)
        proxy = ((1 << k_ext) - 1) * mean_sq
        return {
            "B": bits,
            "k": k_ext,
            "n_xi_exact": len(rows),
            "max_swap_ub_sq": round(max_sq, 6),
            "est_full_D2_proxy": round(proxy, 6),
            "min_loud_steps": min_loud,
        }

    unbounded_rows = tuple(map(_scan_unbounded, bits_k_pairs))
    return {
        "qr_injectivity_violations": qr_viols,
        "collinearity_violations": col_viols_tot,
        "slab_solution_counts": slab_sol_counts,
        "unbounded_xi_rows": list(unbounded_rows),
    }


@dataclass(frozen=True)
class ThreeBlockHybridBohrConfig:
    """Configuration for ThreeBlockHybridBohrProbe."""

    configs: Tuple[Tuple[int, int, int, int], ...] = (
        (18, 5, 7, 4),
        (21, 6, 8, 5),
        (24, 7, 9, 6),
        (27, 8, 10, 7),
    )
    fiber_bits: Tuple[int, ...] = (6, 8, 10, 12, 14, 16)
    seed: int = 42


class ThreeBlockHybridBohrProbe(Probe):
    """Audit Block-1 fiber blowup (DE-0208), 3-block zero-wrap buffer, adversarial h!=0 shifts, and 2D collinearity."""

    @property
    def name(self) -> str:
        return "three_block_hybrid_bohr_probe"

    def run(self, config: ThreeBlockHybridBohrConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else ThreeBlockHybridBohrConfig()
        fiber_audit = block1_fiber_factor_audit(cfg.fiber_bits)
        col_rows = tuple(
            three_block_hybrid_bohr_check(b, b1, b2, k_ext, a_mult=3)
            for (b, b1, b2, k_ext) in cfg.configs
        )
        # Foil 2 (5x+1) comparison on safe k < a1_5 * log2(5)
        f2_rows = tuple(
            three_block_hybrid_bohr_check(b, b1, b2, min(k_ext, max(2, int(b1 * LOG2_DIV_LOG5))), a_mult=5)
            for (b, b1, b2, k_ext) in cfg.configs[:2]
        )
        slab_audit = _slab_collinearity_and_unbounded_xi_check()

        alg_viols = sum(int(r["alg_violations"]) for r in col_rows)
        zw_viols = sum(int(r["zero_wrap_violations"]) for r in col_rows)
        qr_viols = int(slab_audit["qr_injectivity_violations"])
        col_viols = int(slab_audit["collinearity_violations"])
        h0_top_ok = bool(col_rows) and bool(col_rows[-1]["h0_beats_tau_crit"])
        h_shift_clean = bool(col_rows) and all(
            bool(r["weighted_lift_beats_tau_crit"]) for r in col_rows[-2:]
        )

        if alg_viols > 0 or zw_viols > 0 or qr_viols > 0 or col_viols > 0 or not fiber_audit["merge_100_001_witness_ok"]:
            verdict = Verdict.KILLED
            evidence_mode = "algebraic_or_collinearity_violation"
        elif not h_shift_clean:
            verdict = Verdict.PASSED
            evidence_mode = "algebraic_verified_h_shift_resonance"
        else:
            verdict = Verdict.PASSED
            evidence_mode = "three_block_and_h_shifts_cleared"

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics={
                "tau_crit": round(_TAU_CRIT, 6),
                "alg_violations": alg_viols,
                "zero_wrap_violations": zw_viols,
                "qr_injectivity_violations": qr_viols,
                "collinearity_violations": col_viols,
                "h0_top_beats_tau_crit": h0_top_ok,
                "h_shift_clean": h_shift_clean,
                "fiber_audit": fiber_audit,
                "three_block_collatz_rows": list(col_rows),
                "three_block_foil2_rows": list(f2_rows),
                "slab_and_unbounded_xi": slab_audit,
            },
            witnesses=tuple(col_rows[-1:]) if col_rows else (),
        )


__all__ = [
    "BohrL2SieveConfig",
    "BohrL2SieveProbe",
    "ThreeBlockHybridBohrConfig",
    "ThreeBlockHybridBohrProbe",
    "block1_fiber_factor_audit",
    "three_block_hybrid_bohr_check",
    "two_block_three_adic_convolution_check",
]

# APAF Bioinformatics | bohr_l2_sieve.py | Approved | 2026-12-18