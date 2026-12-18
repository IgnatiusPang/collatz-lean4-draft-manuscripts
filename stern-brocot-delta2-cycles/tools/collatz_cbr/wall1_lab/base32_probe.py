"""Avenue 4 (Exploratory): Akiyama-Frougny-Sakarovitch base-3/2 numeration probe."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, islice, takewhile
import random
from typing import Dict, Sequence, Tuple

from .models import Ghost, ParityWord, Shell, ShortcutMap, Verdict
from .probes import Probe, ProbeResult


def to_base32_digits(n: int) -> Tuple[int, ...]:
    """Return MSB-first base-3/2 digits in {0, 1, 2} where 2*N_i = 3*N_{i+1} + d_i (loop-free)."""
    if n < 0:
        raise ValueError(f"n must be non-negative, got {n}")
    if n == 0:
        return ()
    max_len = 2 * n.bit_length() + 6

    def _step(state: Tuple[int, int], _idx: int) -> Tuple[int, int]:
        cur, _ = state
        if cur == 0:
            return (0, -1)
        d0 = (2 * cur) % 3
        return ((2 * cur - d0) // 3, d0)

    raw = islice(accumulate(range(max_len), _step, initial=(n, -1)), 1, None)
    lsb_first = tuple(st[1] for st in takewhile(lambda st: st[1] >= 0, raw))
    return tuple(reversed(lsb_first))


def from_base32_digits(digits_msb: Sequence[int]) -> int:
    """Reconstruct integer n from MSB-first base-3/2 digits via N_i = (3*N_{i+1} + d_i) / 2."""

    def _step(acc: int, digit: int) -> int:
        num = 3 * acc + digit
        if num % 2 != 0:
            raise ValueError(f"Invalid base-3/2 digit sequence at digit {digit}, state {acc}")
        return num // 2

    return reduce(_step, digits_msb, 0)


def _digit_stats(nums: Tuple[int, ...]) -> Dict[str, object]:
    """Compute base-3/2 digit frequencies (p0, p1, p2) and division-by-2 carry metrics."""
    if not nums:
        return {"count": 0, "p0": 0.0, "p1": 0.0, "p2": 0.0, "mean_len": 0.0}
    digs_list = tuple(map(to_base32_digits, nums))
    tot_digs = sum(len(d) for d in digs_list)
    c0 = sum(d.count(0) for d in digs_list)
    c1 = sum(d.count(1) for d in digs_list)
    c2 = sum(d.count(2) for d in digs_list)

    # Measure even-step division-by-2 delta_len and digit preservation on doubled inputs 2*x
    def _div2_metrics(val: int) -> Tuple[int, int]:
        even_val = 2 * val
        d_even = to_base32_digits(even_val)
        d_half = to_base32_digits(val)
        delta_len = len(d_even) - len(d_half)
        # Number of differing MSB-aligned positions over common prefix
        common = min(len(d_even), len(d_half))
        diff_cnt = sum(1 for idx in range(common) if d_even[idx] != d_half[idx]) + abs(
            len(d_even) - len(d_half)
        )
        return (1 if delta_len == 2 else 0, diff_cnt)

    div_rows = tuple(map(_div2_metrics, nums))
    frac_dl2 = sum(r[0] for r in div_rows) / len(div_rows)
    mean_carry_diff = sum(r[1] for r in div_rows) / len(div_rows)

    return {
        "count": len(nums),
        "p0": round(c0 / max(1, tot_digs), 4),
        "p1": round(c1 / max(1, tot_digs), 4),
        "p2": round(c2 / max(1, tot_digs), 4),
        "mean_len": round(tot_digs / len(nums), 3),
        "frac_div2_delta_len_2": round(frac_dl2, 4),
        "mean_div2_digit_diff": round(mean_carry_diff, 3),
    }


@dataclass(frozen=True)
class Base32Config:
    """Configuration for Avenue 4 Base32NumerationProbe."""

    bits_list: Tuple[int, ...] = (8, 10, 12)
    seed: int = 42


class Base32NumerationProbe(Probe):
    """Test AFS base-3/2 digit statistics and carry depth vs Foil 1b, Foil 2, Foil 3, and random."""

    @property
    def name(self) -> str:
        return "base32_numeration_probe"

    def run(self, config: Base32Config | None = None) -> ProbeResult:
        cfg = config if config is not None else Base32Config()

        # 1. Verify exact base-3/2 algebraic laws across x in [4, 250]
        def _check_laws(x: int) -> Tuple[int, int, int, int]:
            dx = to_base32_digits(x)
            rt_v = 0 if from_base32_digits(dx) == x else 1
            odd_p_v = 0
            odd_m_v = 0
            ev_v = 0
            if x % 2 == 1:
                y_p = (3 * x + 1) // 2
                y_m = (3 * x - 1) // 2
                if to_base32_digits(y_p) != dx + (1,):
                    odd_p_v = 1
                if x >= 3 and to_base32_digits(y_m) != to_base32_digits(x - 1) + (2,):
                    odd_m_v = 1
            else:
                dl = len(dx) - len(to_base32_digits(x // 2))
                if dl not in (1, 2):
                    ev_v = 1
            return (rt_v, odd_p_v, odd_m_v, ev_v)

        law_rows = tuple(map(_check_laws, range(4, 251)))
        law_viols = sum(r[0] + r[1] + r[2] + r[3] for r in law_rows)

        # 2. Statistical comparison on strict-ballot survivors across B = 8, 10, 12 (L = 2*B)
        def _analyse_b(bits: int) -> Dict[str, object]:
            horizon = 2 * bits
            rng = random.Random(cfg.seed + bits * 17)
            surv_p = Shell(bits).strict_ballot_survivors(ShortcutMap(3, 1), horizon=horizon)
            surv_m = Shell(bits).strict_ballot_survivors(ShortcutMap(3, -1), horizon=horizon)
            surv_5 = Shell(bits).strict_ballot_survivors(ShortcutMap(5, 1), horizon=horizon)
            xs_p = tuple(orb.x0 for orb in surv_p)
            ys_p = tuple(orb.states[-1] for orb in surv_p)
            xs_m = tuple(orb.x0 for orb in surv_m)
            xs_5 = tuple(orb.x0 for orb in islice(surv_5, 120))
            odd_pool = Shell(bits).odd_seeds()
            rand_sample = tuple(rng.sample(odd_pool, min(len(xs_p), len(odd_pool)))) if xs_p else ()

            # Foil 3 translated shell ghost outputs mod 2^(4*B)
            f3_shell = Shell(bits).translated_shell_survivors(
                (1 << bits) - 1, ShortcutMap(3, 1), horizon=horizon
            )
            xs_f3 = tuple(orb.x0 for orb in f3_shell)

            st_p = _digit_stats(xs_p)
            st_yp = _digit_stats(ys_p)
            st_m = _digit_stats(xs_m)
            st_5 = _digit_stats(xs_5)
            st_rand = _digit_stats(rand_sample)
            st_f3 = _digit_stats(xs_f3)
            p_gap_rand = max(
                abs(float(st_p["p0"]) - float(st_rand["p0"])),
                abs(float(st_p["p1"]) - float(st_rand["p1"])),
                abs(float(st_p["p2"]) - float(st_rand["p2"])),
            )
            p_gap_f1a = max(
                abs(float(st_p["p0"]) - float(st_m["p0"])),
                abs(float(st_p["p1"]) - float(st_m["p1"])),
                abs(float(st_p["p2"]) - float(st_m["p2"])),
            )
            return {
                "B": bits,
                "L": horizon,
                "surv_3x+1": st_p,
                "outputs_3x+1": st_yp,
                "surv_3x-1": st_m,
                "surv_5x+1": st_5,
                "random_odd": st_rand,
                "foil3_top_shell": st_f3,
                "max_digit_freq_gap_vs_rand": round(p_gap_rand, 4),
                "max_digit_freq_gap_vs_3x-1": round(p_gap_f1a, 4),
            }

        b_rows = tuple(map(_analyse_b, cfg.bits_list))
        top_row = b_rows[-1] if b_rows else None
        overlaps_controls = (
            top_row is not None
            and float(top_row["max_digit_freq_gap_vs_rand"]) < 0.08
            and float(top_row["max_digit_freq_gap_vs_3x-1"]) < 0.08
        )
        verdict = Verdict.KILLED if (law_viols > 0 or overlaps_controls) else Verdict.PASSED
        kill_reason = (
            f"At B={top_row['B']}, base-3/2 digit distribution overlaps random odd (max gap "
            f"{top_row['max_digit_freq_gap_vs_rand']}) and Foil 1a 3x-1 (max gap "
            f"{top_row['max_digit_freq_gap_vs_3x-1']}) despite exact append-1 vs append-2 step law."
            if overlaps_controls
            else ("Algebraic law violation" if law_viols > 0 else "")
        )

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode="base32_laws_verified_stats_killed" if (law_viols == 0 and overlaps_controls) else "checked",
            seed=cfg.seed,
            metrics={
                "algebraic_law_violations": law_viols,
                "overlaps_controls_at_top_B": overlaps_controls,
                "kill_reason": kill_reason,
                "rows": list(b_rows),
            },
            witnesses=tuple(b_rows[-1:]) if b_rows else (),
        )


__all__ = [
    "Base32Config",
    "Base32NumerationProbe",
    "from_base32_digits",
    "to_base32_digits",
]

# APAF Bioinformatics | base32_probe.py | Approved | 2026-12-18