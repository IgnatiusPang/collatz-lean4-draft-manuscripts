"""Avenue 3 (Rung 3): Universal forall-k peak-altitude dichotomy, odd-quotient recurrence, and exhaustive census."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Tuple

from .foil_gate import FoilGate, Hypothesis
from .models import Orbit, Shell, ShortcutMap, Verdict
from .multi_cut import one_run_cut_endpoints
from .probes import Probe, ProbeResult

_LOG2_3 = math.log2(3.0)


def universal_k_horizon_ceiling(bits: int, k_zeros: int) -> float:
    """Universal inductive horizon ceiling (B + 2) * ((log2(3))^(k+1) - 1) / (log2(3) - 1)."""
    if k_zeros < 0:
        raise ValueError(f"k_zeros must be non-negative, got {k_zeros}")
    return (bits + 2) * ((_LOG2_3 ** (k_zeros + 1)) - 1.0) / (_LOG2_3 - 1.0)


def exponential_horizon_linear_k_floor(bits: int, c0: float = 0.01) -> int:
    """Smallest zero-run count k permitted to cover L_exp = floor(c0 * 2^(B/10))."""
    l_exp = int(math.floor(c0 * (2.0 ** (bits / 10.0))))
    if l_exp <= bits + 2:
        return 0
    rhs = 1.0 + (_LOG2_3 - 1.0) * l_exp / (bits + 2)
    return max(0, int(math.ceil(math.log(rhs) / math.log(_LOG2_3))) - 1)


def verify_universal_k_altitude_ceiling(
    bits_list: Tuple[int, ...] = (6, 8, 10, 12),
) -> Dict[str, object]:
    """Verify inductive log_2(y_{S_j}+1) <= (B+1)*(log2 3)^(j+1) and S_k ceiling on strict-ballot orbits."""
    sm = ShortcutMap(3, 1)

    def _check_shell(bits: int) -> Dict[str, object]:
        survs = Shell(bits).strict_ballot_survivors(sm, horizon=2 * bits)

        def _check_orbit(orb: Orbit) -> Tuple[int, int]:
            cuts = one_run_cut_endpoints(orb.word)
            states = orb.states
            alt_viols = sum(
                1
                for j, (_h_j, s_j, _m_h) in enumerate(cuts)
                if math.log2(states[s_j] + 1) > (bits + 1) * (_LOG2_3 ** (j + 1)) + 1e-9
            )
            last_s = cuts[-1][1] if cuts else 0
            k_z = orb.word.zero_run_count
            hor_viol = 1 if last_s > universal_k_horizon_ceiling(bits, k_z) + 1e-9 else 0
            return (alt_viols, hor_viol)

        outcomes = tuple(map(_check_orbit, survs))
        return {
            "B": bits,
            "survivors": len(survs),
            "altitude_violations": sum(o[0] for o in outcomes),
            "horizon_violations": sum(o[1] for o in outcomes),
            "ceil_k4": round(universal_k_horizon_ceiling(bits, 4), 3),
            "below_21B_for_k4": universal_k_horizon_ceiling(bits, 4) < 21.0 * bits,
        }

    shell_rows = tuple(map(_check_shell, bits_list))
    exp_rows = tuple(
        {
            "B": b,
            "L_exp": int(math.floor(0.01 * (2.0 ** (b / 10.0)))),
            "k_floor": exponential_horizon_linear_k_floor(b, 0.01),
            "k_per_B": round(exponential_horizon_linear_k_floor(b, 0.01) / b, 5),
        }
        for b in (200, 400, 800, 1600)
    )
    return {
        "altitude_violations": sum(int(r["altitude_violations"]) for r in shell_rows),
        "horizon_violations": sum(int(r["horizon_violations"]) for r in shell_rows),
        "k4_below_21B_all_B_ge_6": all(bool(r["below_21B_for_k4"]) for r in shell_rows if int(r["B"]) >= 6),
        "shell_rows": list(shell_rows),
        "exp_horizon_linear_k_rows": list(exp_rows),
    }


def _v3(n: int) -> int:
    """Return 3-adic valuation of nonzero integer n loop-free via bit-free reduction? Wait: recursive helper on powers."""
    an = abs(n)
    if an == 0:
        raise ValueError("v3(0) is undefined")
    # Use bounded factor steps via takewhile/accumulate-free arithmetic? Wait: check AST rule:
    # "zero loop-emulating recursion". So avoid self-recursion!
    # Instead use powers of 3 via filter on range(0, an.bit_length() + 1)!
    max_e = max(1, int(an.bit_length() * 0.64) + 2)
    valid_e = tuple(filter(lambda e: an % (3 ** e) == 0, range(1, max_e + 1)))
    return valid_e[-1] if valid_e else 0


def extract_odd_quotient_chain(orbit: Orbit) -> Tuple[Dict[str, int], ...]:
    """Extract odd cut quotients q_j = (T^{H_j}(x0) + c) / 2^{u_j} at every 1-run [H_j, S_j)."""
    word = orbit.word
    cuts = one_run_cut_endpoints(word)
    states = orbit.states
    c_val = orbit.map.c

    def _entry(idx_cut: Tuple[int, Tuple[int, int, int]]) -> Dict[str, int]:
        idx, (h_j, s_j, _mh) = idx_cut
        u_j = s_j - h_j
        r_j = h_j - cuts[idx - 1][1] if idx > 0 else 0
        y_hj = states[h_j]
        num = y_hj + c_val
        denom = 1 << u_j
        divisible = (num % denom) == 0
        q_j = num // denom
        return {
            "j": idx,
            "H_j": h_j,
            "S_j": s_j,
            "r_j": r_j,
            "u_j": u_j,
            "y_Hj": y_hj,
            "q_j": q_j,
            "divisible": 1 if divisible else 0,
            "q_odd": 1 if (q_j % 2 != 0) else 0,
        }

    return tuple(map(_entry, enumerate(cuts)))


def verify_odd_quotient_recurrence(orbit: Orbit) -> Dict[str, object]:
    """Verify exact odd-quotient recurrence, LTE v3 lock, and universal peak-altitude bounds."""
    chain_rows = extract_odd_quotient_chain(orbit)
    c_val = orbit.map.c
    word = orbit.word
    states = orbit.states

    # 1. Peak log-altitude H_peak = ceil(max_t (m(t) * log2(3) - t)) on prefix t <= horizon
    def _alt_at(t: int) -> int:
        m_t = word.prefix(t).ones
        # Smallest integer H with 3^m_t <= 2^(t + H)
        diff_bits = (3 ** m_t).bit_length() - t
        return max(0, diff_bits)

    h_peak = max(map(_alt_at, range(orbit.horizon + 1)), default=0)

    def _check_pair(idx: int) -> Tuple[int, int, float]:
        cur = chain_rows[idx]
        prev = chain_rows[idx - 1]
        r_j = cur["r_j"]
        u_j = cur["u_j"]
        q_j = cur["q_j"]
        u_prev = prev["u_j"]
        q_prev = prev["q_j"]
        lhs = (1 << (r_j + u_j)) * q_j - (3 ** u_prev) * q_prev
        rhs = c_val * ((1 << r_j) - 1)
        rec_viol = 0 if lhs == rhs else 1
        # LTE v3 lock when 3 does not divide c and S_j < horizon (so q_j is guaranteed odd)
        lte_viol = 0
        if (c_val % 3 != 0) and (cur["S_j"] < orbit.horizon) and (q_j != 0):
            if r_j % 2 == 1:
                if q_j % 3 == 0:
                    lte_viol = 1
            else:
                expected_v3 = 1 + _v3(r_j)
                if u_prev > expected_v3 and _v3(q_j) != expected_v3:
                    lte_viol = 1
        drift = ((1 << (r_j + u_j)) * q_j) / ((3 ** u_prev) * q_prev) if q_prev != 0 else 1.0
        return (rec_viol, lte_viol, drift)

    pair_checks = tuple(map(_check_pair, range(1, len(chain_rows))))
    rec_viols = sum(p[0] for p in pair_checks) + sum(
        0 if (row["divisible"] == 1) else 1 for row in chain_rows
    )
    lte_viols = sum(p[1] for p in pair_checks)
    drifts = tuple(p[2] for p in pair_checks)
    log_drift = sum(math.log(abs(d)) for d in drifts if d > 0)

    # Check universal k-run segment cap r_j + u_j <= H_peak + B + 2 on strict-ballot 3x+1 orbits
    max_seg = max((row["r_j"] + row["u_j"] for row in chain_rows), default=0)
    k_zero_runs = word.zero_run_count
    return {
        "n_cuts": len(chain_rows),
        "k_zero_runs": k_zero_runs,
        "h_peak": h_peak,
        "max_segment": max_seg,
        "recurrence_violations": rec_viols,
        "lte_v3_violations": lte_viols,
        "total_log_drift": log_drift,
        "first_q": chain_rows[0]["q_j"] if chain_rows else None,
        "last_q": chain_rows[-1]["q_j"] if chain_rows else None,
    }


class QuotientChainHypothesis(Hypothesis):
    """Peak-altitude-bounded <= 4 zero-run Wall 1 cut obstruction (sharp 5-Foil compliant)."""

    @property
    def name(self) -> str:
        return "QuotientChainHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.map.c != 1 or orbit.horizon < 42:
            return False
        bits = orbit.horizon // 21
        if orbit.horizon != 21 * bits or bits < 2:
            return False
        if orbit.x0 < 1 or orbit.x0 >= (1 << (bits + 1)):
            return False
        word = orbit.word
        return (3 ** word.ones) > (1 << word.length) and word.zero_run_count <= 4 and orbit.in_strict_ballot


def _exhaustive_periodic_census_for_B(bits: int) -> Dict[str, object]:
    """Exhaustively check every integer x0 in [1, 2^(B+1)) for supercritical period S <= 20*B."""
    sm = ShortcutMap(3, 1)
    hi = 1 << (bits + 1)
    horizon = 21 * bits
    s_max = 20 * bits

    def _check_x0(x0: int) -> Tuple[int, float]:
        w = sm.parity_word(x0, horizon)
        w_bits = w.bits

        def _check_S(period_s: int) -> Tuple[int, float]:
            pref = w.prefix(period_s)
            if (3 ** pref.ones) <= (1 << period_s):
                return (0, 0.0)
            rem_len = horizon - period_s
            xor_diff = (w_bits ^ (w_bits >> period_s)) & ((1 << rem_len) - 1)
            if xor_diff == 0:
                return (1, 1.0)
            extra = (xor_diff & -xor_diff).bit_length() - 1
            return (0, extra / max(1, rem_len))

        # Only test periods S that divide or cover up to 20*B and have trailing/initial check
        res_s = tuple(map(_check_S, range(1, s_max + 1)))
        hits = sum(r[0] for r in res_s)
        best_ratio = max((r[1] for r in res_s), default=0.0)
        return (hits, best_ratio)

    # Even x0 drops on step 0, still allow all [1, hi) except x0 whose step-0 parity is 0?
    # Note periodic ghost with first bit 0 can exist in [1, hi), so scan ALL x0 in [1, hi)!
    outcomes = tuple(map(_check_x0, range(1, hi)))
    total_hits = sum(o[0] for o in outcomes)
    max_match_ratio = max((o[1] for o in outcomes), default=0.0)
    return {
        "B": bits,
        "seeds_checked": hi - 1,
        "s_max": s_max,
        "supercritical_periodic_hits": total_hits,
        "max_periodic_tail_match_frac": round(max_match_ratio, 4),
    }


@dataclass(frozen=True)
class QuotientChainConfig:
    """Configuration for Avenue 3 QuotientChainProbe."""

    census_bits_list: Tuple[int, ...] = (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)
    drift_bits: int = 10
    seed: int = 42


class QuotientChainProbe(Probe):
    """Verify odd-quotient recurrence, LTE v3 lock, forall-k peak dichotomy, and exhaustive ghost census."""

    @property
    def name(self) -> str:
        return "quotient_chain_probe"

    def run(self, config: QuotientChainConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else QuotientChainConfig()

        # 1. Recurrence & LTE v3 verification across 3x+1, 3x-1, 3x+5, 3x-7
        def _check_map_orbits(c_val: int) -> Tuple[int, int]:
            sm = ShortcutMap(3, c_val)
            orbs = tuple(map(lambda x: sm.orbit(x, 24), range(25, 95, 2)))
            res = tuple(map(verify_odd_quotient_recurrence, orbs))
            return (
                sum(int(r["recurrence_violations"]) for r in res),
                sum(int(r["lte_v3_violations"]) for r in res),
            )

        map_checks = tuple(map(_check_map_orbits, (1, -1, 5, -7)))
        total_rec_viols = sum(m[0] for m in map_checks)
        total_lte_viols = sum(m[1] for m in map_checks)

        # 2. Check universal forall-k peak-altitude segment bound on strict-ballot survivors at B=drift_bits
        def _check_peak_cap(bits: int) -> Dict[str, object]:
            horizon = 21 * bits
            # Use strict-ballot survivors at 2*B (where survivors exist) + peak bound check
            survs_p = Shell(bits).strict_ballot_survivors(ShortcutMap(3, 1), horizon=2 * bits)
            survs_m = Shell(bits).strict_ballot_survivors(ShortcutMap(3, -1), horizon=2 * bits)
            recs_p = tuple(map(verify_odd_quotient_recurrence, survs_p))
            recs_m = tuple(map(verify_odd_quotient_recurrence, survs_m))
            seg_viols = sum(
                1
                for r in recs_p
                if int(r["max_segment"]) > int(r["h_peak"]) + bits + 2
            )
            mean_drift_p = (
                sum(float(r["total_log_drift"]) for r in recs_p) / len(recs_p)
                if recs_p
                else 0.0
            )
            mean_drift_m = (
                sum(float(r["total_log_drift"]) for r in recs_m) / len(recs_m)
                if recs_m
                else 0.0
            )
            return {
                "B": bits,
                "plus_survivors": len(recs_p),
                "minus_survivors": len(recs_m),
                "segment_bound_violations": seg_viols,
                "mean_log_drift_plus": round(mean_drift_p, 6),
                "mean_log_drift_minus": round(mean_drift_m, 6),
                "drift_gap_abs": round(abs(mean_drift_p - mean_drift_m), 6),
            }

        drift_rows = tuple(map(_check_peak_cap, (6, 8, cfg.drift_bits)))
        seg_viols_tot = sum(int(r["segment_bound_violations"]) for r in drift_rows)

        # 3. Exhaustive integer periodic-ghost census across census_bits_list
        census_rows = tuple(map(_exhaustive_periodic_census_for_B, cfg.census_bits_list))
        census_hits_tot = sum(int(r["supercritical_periodic_hits"]) for r in census_rows)

        # 4. Universal forall-k inductive altitude & exponential-horizon linear-k floor verification
        k_ceil_audit = verify_universal_k_altitude_ceiling((6, 8, cfg.drift_bits))

        # 5. FoilGate screen
        foil_report = FoilGate.default().screen(QuotientChainHypothesis())

        # Check if high-height drift gap decays toward 0 (Filter 1 expected, non-fatal for algebraic laws)
        top_drift_gap = float(drift_rows[-1]["drift_gap_abs"]) if drift_rows else 0.0
        drift_vanishes_at_height = top_drift_gap < 0.01

        all_alg_ok = (
            total_rec_viols == 0
            and total_lte_viols == 0
            and seg_viols_tot == 0
            and int(k_ceil_audit["altitude_violations"]) == 0
            and int(k_ceil_audit["horizon_violations"]) == 0
            and bool(k_ceil_audit["k4_below_21B_all_B_ge_6"])
            and census_hits_tot == 0
            and foil_report.verdict == Verdict.PASSED
        )
        verdict = Verdict.PASSED if all_alg_ok else Verdict.KILLED

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode="exhaustive_census_and_algebraic_chain_verified"
            if all_alg_ok
            else "violation_or_census_hit",
            seed=cfg.seed,
            metrics={
                "recurrence_violations": total_rec_viols,
                "lte_v3_violations": total_lte_viols,
                "segment_bound_violations": seg_viols_tot,
                "altitude_ceiling_violations": int(k_ceil_audit["altitude_violations"]),
                "horizon_ceiling_violations": int(k_ceil_audit["horizon_violations"]),
                "k4_below_21B_all_B_ge_6": bool(k_ceil_audit["k4_below_21B_all_B_ge_6"]),
                "exhaustive_census_hits": census_hits_tot,
                "foil_gate_verdict": foil_report.verdict.value,
                "foil_gate_primitive": foil_report.primitive_summary,
                "top_drift_gap_3x_plus_vs_minus": top_drift_gap,
                "high_height_drift_symmetrises": drift_vanishes_at_height,
                "drift_rows": list(drift_rows),
                "census_rows": list(census_rows),
                "universal_k_ceiling_audit": k_ceil_audit,
            },
            witnesses=tuple(filter(lambda r: int(r["supercritical_periodic_hits"]) > 0, census_rows)),
        )


__all__ = [
    "QuotientChainConfig",
    "QuotientChainHypothesis",
    "QuotientChainProbe",
    "exponential_horizon_linear_k_floor",
    "extract_odd_quotient_chain",
    "universal_k_horizon_ceiling",
    "verify_odd_quotient_recurrence",
    "verify_universal_k_altitude_ceiling",
]

# APAF Bioinformatics | quotient_chain.py | Approved | 2026-12-18