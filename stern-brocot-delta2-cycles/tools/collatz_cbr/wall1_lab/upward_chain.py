"""Avenue 2 (Rung 2): Exponential-horizon #579 upward-exit & inter-shell chain coupling probe."""

from __future__ import annotations

from dataclasses import dataclass
from itertools import chain, islice
import math
from typing import Dict, Tuple

from .models import ShortcutMap, Verdict
from .probes import Probe, ProbeResult


def _upward_exits_for_map(
    shortcut_map: ShortcutMap,
    bits: int,
    horizon: int,
) -> Tuple[int, ...]:
    """Return all L-step upward-exit points in [0, 2^(B+1)) without loops."""
    thresh = 1 << (bits + 1)
    # First odd step must land >= thresh: a*x + c >= 2*thresh.
    x_min_raw = math.ceil((2 * thresh - shortcut_map.c) / shortcut_map.a)
    x_start = max(1, x_min_raw)
    if x_start % 2 == 0:
        x_start += 1

    def _is_exit(x0: int) -> bool:
        states = shortcut_map.iterate(x0, horizon)
        return all(val >= thresh for val in islice(states, 1, None))

    return tuple(filter(_is_exit, range(x_start, thresh, 2)))


def _find_chained_lag(
    shortcut_map: ShortcutMap,
    x0: int,
    next_exits: frozenset,
    search_steps: int,
) -> int | None:
    """Return earliest step t >= 1 where T^t(x0) lies in next_exits, else None."""
    states = shortcut_map.iterate(x0, search_steps)
    hits = tuple(
        filter(
            lambda item: item[1] in next_exits,
            enumerate(islice(states, 1, None), start=1),
        )
    )
    return hits[0][0] if hits else None


@dataclass(frozen=True)
class UpwardChainConfig:
    """Configuration for Avenue 2 UpwardChainProbe."""

    bits_list: Tuple[int, ...] = (6, 8, 10, 12, 14)
    horizon_mults: Tuple[int, ...] = (2, 3)
    seed: int = 42


class UpwardChainProbe(Probe):
    """Measure inter-shell upward-exit chaining B -> B+1 -> B+2 across 3x+1 and 5-Foil maps."""

    @property
    def name(self) -> str:
        return "upward_chain_probe"

    def run(self, config: UpwardChainConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else UpwardChainConfig()
        maps = (
            ("collatz_3x+1", ShortcutMap(3, 1)),
            ("foil1a_3x-1", ShortcutMap(3, -1)),
            ("foil2_5x+1", ShortcutMap(5, 1)),
        )

        def _analyse_shell_mult(bits: int, mult: int) -> Dict[str, object]:
            horizon = mult * bits
            search_steps = max(2 * horizon, 4 * bits)

            def _eval_map(entry: Tuple[str, ShortcutMap]) -> Tuple[str, Dict[str, object]]:
                label, sm = entry
                u0 = _upward_exits_for_map(sm, bits, horizon)
                u1 = frozenset(_upward_exits_for_map(sm, bits + 1, horizon))
                u2 = frozenset(_upward_exits_for_map(sm, bits + 2, horizon))
                mod4_ok = (
                    all((x % 4) == 3 for x in u0)
                    if label == "collatz_3x+1"
                    else (all((x % 4) == 1 for x in u0) if label == "foil1a_3x-1" else True)
                )

                # Chain B -> B+1 and B -> B+1 -> B+2
                u1_lags = tuple(
                    filter(
                        lambda pair: pair[1] is not None,
                        map(
                            lambda x: (x, _find_chained_lag(sm, x, u1, search_steps)),
                            u0,
                        ),
                    )
                )

                def _chains_to_u2(pair: Tuple[int, int | None]) -> bool:
                    x0, lag1 = pair
                    if lag1 is None:
                        return False
                    y1 = sm.iterate(x0, lag1)[-1]
                    return _find_chained_lag(sm, y1, u2, search_steps) is not None

                u2_chained = tuple(filter(_chains_to_u2, u1_lags))
                c0 = len(u0)
                c1 = len(u1_lags)
                c2 = len(u2_chained)
                mean_lag = (
                    round(sum(int(p[1]) for p in u1_lags if p[1] is not None) / c1, 3)
                    if c1 > 0
                    else None
                )
                return (
                    label,
                    {
                        "count_1shell": c0,
                        "count_2shell": c1,
                        "count_3shell": c2,
                        "chain_frac_1to2": round(c1 / c0, 4) if c0 > 0 else 0.0,
                        "exp_1shell": round(math.log2(c0) / bits, 4) if c0 > 0 else None,
                        "exp_2shell": round(math.log2(c1) / bits, 4) if c1 > 0 else None,
                        "exp_3shell": round(math.log2(c2) / bits, 4) if c2 > 0 else None,
                        "mean_lag_steps": mean_lag,
                        "mod4_lock_ok": mod4_ok,
                    },
                )

            per_map = dict(map(_eval_map, maps))
            # Check Foil 1b growing offset 3x - k with k = 2^(B-3) + 1 (if B >= 4)
            k_1b = (1 << max(1, bits - 3)) + 1
            f1b_sm = ShortcutMap(3, -k_1b)
            f1b_u0 = _upward_exits_for_map(f1b_sm, bits, horizon)
            return {
                "B": bits,
                "mult": mult,
                "L": horizon,
                "maps": per_map,
                "foil1b_k": k_1b,
                "foil1b_count_1shell": len(f1b_u0),
            }

        pairs = tuple(
            chain.from_iterable(
                map(lambda b: tuple(map(lambda m: (b, m), cfg.horizon_mults)), cfg.bits_list)
            )
        )
        rows = tuple(map(lambda bm: _analyse_shell_mult(bm[0], bm[1]), pairs))

        # Verify zero 21*B upward exits on accessible shells B = 6..12 and mod4 locks
        mod4_violations = sum(
            0 if (r["maps"]["collatz_3x+1"]["mod4_lock_ok"] and r["maps"]["foil1a_3x-1"]["mod4_lock_ok"]) else 1
            for r in rows
        )
        wu_21b_hits = sum(
            len(_upward_exits_for_map(ShortcutMap(3, 1), b, 21 * b))
            for b in filter(lambda x: x <= 12, cfg.bits_list)
        )

        # Check Kill Condition on chain thinning at mult=2: does exp_2shell rise with B and match Foil 1a?
        mult2_rows = tuple(filter(lambda r: int(r["mult"]) == 2, rows))
        exp2_series = tuple(
            r["maps"]["collatz_3x+1"]["exp_2shell"]
            for r in mult2_rows
            if r["maps"]["collatz_3x+1"]["exp_2shell"] is not None
        )
        f1a_top = mult2_rows[-1]["maps"]["foil1a_3x-1"] if mult2_rows else None
        col_top = mult2_rows[-1]["maps"]["collatz_3x+1"] if mult2_rows else None
        chain_rises_with_b = len(exp2_series) >= 3 and float(exp2_series[-1]) > float(exp2_series[0])
        overlaps_3x_minus_1 = (
            f1a_top is not None
            and col_top is not None
            and f1a_top["exp_2shell"] is not None
            and col_top["exp_2shell"] is not None
            and abs(float(col_top["exp_2shell"]) - float(f1a_top["exp_2shell"])) < 0.08
        )

        chain_thinning_killed = chain_rises_with_b and overlaps_3x_minus_1
        verdict = Verdict.KILLED if chain_thinning_killed else Verdict.PASSED
        evidence_mode = (
            "chain_thinning_killed_de0194_overlap"
            if chain_thinning_killed
            else "upward_chain_verified"
        )
        kill_reason = (
            f"2-shell chained exponent at L=2B rises with B ({list(exp2_series)}) and overlaps "
            f"Foil 1a 3x-1 ({f1a_top['exp_2shell']} vs {col_top['exp_2shell']} at top B), reproducing DE-0194."
            if chain_thinning_killed
            else ""
        )

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics={
                "mod4_lock_violations": mod4_violations,
                "wu_21B_upward_exits_B_le_12": wu_21b_hits,
                "mult2_exp_2shell_series": list(exp2_series),
                "chain_rises_with_B": chain_rises_with_b,
                "overlaps_foil1a_3x_minus_1": overlaps_3x_minus_1,
                "kill_reason": kill_reason,
                "rows": list(rows),
            },
            witnesses=tuple(mult2_rows[-1:]) if mult2_rows else (),
        )


__all__ = ["UpwardChainConfig", "UpwardChainProbe"]

# APAF Bioinformatics | upward_chain.py | Approved | 2026-12-18