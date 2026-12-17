"""Functional (loop-free) Track B probes for shell-shift identity, near-critical band thinning, and Bohr rigidity (#581 / DE-0202)."""

from __future__ import annotations

from functools import reduce
import math
from typing import Dict, Sequence, Tuple

from .core import shortcut_step
from .fiber_collapse_and_half_fib_probes import _trace_ballot_orbit


def _binary_entropy(p: float) -> float:
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def _signed_mod(val: int, mod: int) -> int:
    rem = val % mod
    return rem - mod if 2 * rem > mod else rem


def _swap_cosine_ub_dp_functional(B: int, m1: int, eta: int) -> float:
    """Loop-free O(B * m1) swap-hypercube cosine upper bound on W_{B, m1}."""
    P = B // 2
    p3 = 3 ** m1

    def step_pair(state: Tuple[Tuple[float, ...], int], _s: int) -> Tuple[Tuple[float, ...], int]:
        dp, p2 = state
        base = (eta * p2) % p3

        def cos_at(j_plus_1: int) -> float:
            p3_j = 3 ** j_plus_1
            rem = abs(_signed_mod(base, p3_j))
            return abs(math.cos(math.pi * (rem / p3_j)))

        def next_entry(j: int) -> float:
            v0 = dp[j]
            v1 = (2.0 * cos_at(j) * dp[j - 1]) if j >= 1 else 0.0
            v2 = dp[j - 2] if j >= 2 else 0.0
            return v0 + v1 + v2

        nxt_dp = tuple(map(next_entry, range(m1 + 1)))
        return (nxt_dp, (p2 * 4) % p3)

    init_dp = (1.0,) + (0.0,) * m1
    final_dp, _ = reduce(step_pair, range(P), (init_dp, 1))
    if B % 2 == 1:
        final_dp = tuple(
            map(lambda j: final_dp[j] + (final_dp[j - 1] if j >= 1 else 0.0), range(m1 + 1))
        )
    return final_dp[m1] / math.comb(B, m1)


def _min_all_paths_phase_dp(B: int, m1: int, eta: int, thresh: float = 1.0 / 26.0) -> Tuple[float, int]:
    """Return (min_sum_theta_sq, min_count_ge_thresh) across all step-{0,1,2} paths (0,0) -> (B//2, m1)."""
    P = B // 2
    p3 = 3 ** m1
    inf_f = 1e18
    inf_i = 10 ** 9

    def step_pair(
        state: Tuple[Tuple[float, ...], Tuple[int, ...], int], _s: int
    ) -> Tuple[Tuple[float, ...], Tuple[int, ...], int]:
        dp_sq, dp_cnt, p2 = state
        base = (eta * p2) % p3

        def cost_at(j: int) -> Tuple[float, int]:
            if j >= m1:
                return (0.0, 0)
            p3_j = 3 ** (j + 1)
            th = abs(_signed_mod(base, p3_j)) / p3_j
            return (th * th, 1 if th >= thresh else 0)

        costs = tuple(map(cost_at, range(m1 + 1)))

        def best_sq(j: int) -> float:
            cands = tuple(
                map(
                    lambda dj: dp_sq[j - dj] + costs[j - dj][0] if j >= dj and dp_sq[j - dj] < inf_f else inf_f,
                    (0, 1, 2),
                )
            )
            return min(cands)

        def best_cnt(j: int) -> int:
            cands = tuple(
                map(
                    lambda dj: dp_cnt[j - dj] + costs[j - dj][1] if j >= dj and dp_cnt[j - dj] < inf_i else inf_i,
                    (0, 1, 2),
                )
            )
            return min(cands)

        return (tuple(map(best_sq, range(m1 + 1))), tuple(map(best_cnt, range(m1 + 1))), (p2 * 4) % p3)

    init_sq = (0.0,) + (inf_f,) * m1
    init_cnt = (0,) + (inf_i,) * m1
    out_sq, out_cnt, _ = reduce(step_pair, range(P), (init_sq, init_cnt, 1))
    return (out_sq[m1], out_cnt[m1])


def probe_horizon_extension_near_critical_bohr(
    B_dp_list: Sequence[int] = (20, 40, 60, 80),
) -> Dict[str, object]:
    """Verify #581 exact shell-shift, near-critical band thinning, Bohr rigidity, and DE-0202 scaling."""
    # 1. Exact translated-shell identity T^B(k * 2^B + r) = k * 3^m1 + y_w (B = 1..6, k = 1..3)
    def check_B_shift(B: int) -> int:
        pow2B = 1 << B

        def check_r(r: int) -> int:
            yr, m1, wc, bits_r, _ = _trace_ballot_orbit(r, B, "3x+1")
            p3 = 3 ** m1
            yw = (wc * pow(pow2B, -1, p3)) % p3

            def check_k(k_sh: int) -> int:
                yk, mk, _, bits_k, _ = _trace_ballot_orbit(k_sh * pow2B + r, B, "3x+1")
                ok = (yr == yw) and (mk == m1) and (bits_k == bits_r) and (yk == k_sh * p3 + yr)
                return 0 if ok else 1

            return (0 if yr < p3 else 1) + sum(map(check_k, (1, 2, 3)))

        return sum(map(check_r, range(pow2B)))

    shell_shift_violations = sum(map(check_B_shift, range(1, 7)))

    # 2. High-weight entropy pruning H_2(16/25) < H_2(log_3 2) and near-critical continuation 25*m2 > 14*k
    p0 = math.log(2.0) / math.log(3.0)
    h_crit = _binary_entropy(p0)
    h_16_25 = _binary_entropy(16.0 / 25.0)
    h_14_25 = _binary_entropy(14.0 / 25.0)

    def check_near_crit_B(pair: Tuple[int, int]) -> int:
        B, k_ext = pair
        pow2B = 1 << B

        def check_seed(r: int) -> int:
            _, m_tot, _, bits_tot, ok_tot = _trace_ballot_orbit(pow2B + r, B + k_ext, "3x+1")
            if not ok_tot:
                return 0
            m1 = sum(bits_tot[:B])
            m2 = m_tot - m1
            if 25 * m1 >= 16 * B:
                return 0
            return 0 if (25 * m2 > 14 * k_ext) else 1

        return sum(map(check_seed, range(pow2B)))

    near_critical_continuation_violations = sum(map(check_near_crit_B, ((4, 1), (7, 2), (8, 2), (11, 3))))

    # 3. 1/26 zero-wrap Bohr phase-run integer rigidity u_{t+1} = 4 * u_t + fired boundary falsifier
    def check_rigidity_eta(eta: int) -> int:
        def check_pair(item: Tuple[int, int, int]) -> int:
            t, j, dj = item
            p3_a = 3 ** (j + 1)
            p3_b = 3 ** (j + dj + 1)
            ua = _signed_mod(eta * (1 << (2 * t)), p3_a)
            ub = _signed_mod(eta * (1 << (2 * t + 2)), p3_b)
            if 26 * abs(ua) < p3_a and 26 * abs(ub) < p3_b:
                return 0 if ub == 4 * ua else 1
            return 0

        triples = tuple(
            reduce(
                lambda a, b: a + b,
                map(
                    lambda t: tuple(
                        reduce(
                            lambda x, y: x + y,
                            map(lambda j: ((t, j, 0), (t, j, 1), (t, j, 2)), range(1, 6)),
                            (),
                        )
                    ),
                    range(0, 6),
                ),
                (),
            )
        )
        return sum(map(check_pair, triples))

    bohr_rigidity_violations = sum(map(check_rigidity_eta, (1, 5, 19, 137, 1640, 5319)))

    # Boundary falsifier for 1/26 rigidity: eta = 7 at t = 0, j = 1, dj = 2 gives
    # u_0 = 7 mod_+- 9 = -2 (|-2|/9 = 2/9 > 1/26) or eta = 1, j = 2 (p3_a = 27), dj = 2 (p3_b = 243):
    # Pick eta = 28: u_0 mod 27 = 1 (26*1 < 27!), 4*28 = 112 mod_+- 243 = 112 != 4 (112/243 > 1/26)
    ua_fals = _signed_mod(28, 27)
    ub_fals = _signed_mod(4 * 28, 243)
    falsifier_rigidity_boundary_fired = (26 * abs(ua_fals) < 27) and (ub_fals != 4 * ua_fals) and (26 * abs(ub_fals) >= 243)

    # 4. Exact O(B * m1) DP across B_dp_list comparing negative-power Bohr vs DE-0182 eta = 1
    def eval_B_dp(B: int) -> Dict[str, object]:
        m1 = int(B * p0) + 1
        k_ext = max(1, B // 40)
        p3 = 3 ** m1
        eta_bohr = pow(1 << (B + k_ext), -1, p3)
        ub_bohr = _swap_cosine_ub_dp_functional(B, m1, eta_bohr)
        ub_one = _swap_cosine_ub_dp_functional(B, m1, 1)
        sq_bohr, hits_bohr = _min_all_paths_phase_dp(B, m1, eta_bohr)
        sq_one, hits_one = _min_all_paths_phase_dp(B, m1, 1)
        return {
            "B": B,
            "m1": m1,
            "k": k_ext,
            "ub_bohr": round(ub_bohr, 8),
            "log2_ub_bohr_over_B": round(math.log2(ub_bohr) / B, 6),
            "ub_eta1": round(ub_one, 6),
            "min_sq_bohr": round(sq_bohr, 6),
            "min_hits_bohr": hits_bohr,
            "min_sq_eta1": round(sq_one, 6),
            "min_hits_eta1": hits_one,
        }

    dp_rows = tuple(map(eval_B_dp, B_dp_list))

    return {
        "shell_shift_violations": shell_shift_violations,
        "h_crit_log3_2": round(h_crit, 6),
        "h_high_16_25": round(h_16_25, 6),
        "h_cont_14_25": round(h_14_25, 6),
        "high_weight_entropy_drop_ok": bool(h_16_25 < h_crit and h_14_25 < 1.0),
        "near_critical_continuation_violations": near_critical_continuation_violations,
        "bohr_rigidity_violations": bohr_rigidity_violations,
        "falsifier_rigidity_boundary_fired": bool(falsifier_rigidity_boundary_fired),
        "dp_rows": dp_rows,
        "bohr_beats_eta1_monotone_ok": bool(
            len(dp_rows) >= 2
            and dp_rows[-1]["ub_bohr"] < dp_rows[0]["ub_bohr"]
            and dp_rows[-1]["min_hits_bohr"] > dp_rows[0]["min_hits_bohr"]
            and dp_rows[-1]["min_hits_eta1"] == dp_rows[0]["min_hits_eta1"]
        ),
    }
