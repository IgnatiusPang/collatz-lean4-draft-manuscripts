"""Layer 7 Direction 3 engine: multi-run & alternating supercritical GhostScanProbe."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, combinations, islice, product
import math
import operator
import random
from typing import Dict, Iterable, Tuple

from .models import Ghost, ParityWord, Verdict
from .probes import Probe, ProbeResult
from .symbolic import HAS_SYMPY, shifted_defect_symbolic

_LOG2 = math.log(2.0)
_LOG3 = math.log(3.0)


def _min_supercritical_ones(period_s: int) -> int:
    """Smallest m >= 1 such that 3^m > 2^period_s (arbitrary-precision integer)."""
    approx = int(math.floor(period_s * (_LOG2 / _LOG3)))
    candidates = range(max(1, approx - 2), period_s + 2)
    pow2 = 1 << period_s
    return next(filter(lambda m: (3 ** m) > pow2, candidates), period_s + 1)


def _cuts_to_runs(period_s: int, cuts: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(map(operator.sub, cuts + (period_s,), (0,) + cuts))


def _exhaustive_runs_for_length(period_s: int, k_runs: int) -> Iterable[Tuple[int, ...]]:
    return map(
        lambda cuts: _cuts_to_runs(period_s, cuts),
        combinations(range(1, period_s), 2 * k_runs),
    )


def _supercritical_k_run_word(
    rng: random.Random,
    k_runs: int,
    s_lo: int,
    s_hi: int,
) -> Tuple[int, ...] | None:
    """Sample a guaranteed supercritical k-zero-run word cleanly via positive compositions."""
    valid_s_lo = max(s_lo, 2 * k_runs + 1)
    if valid_s_lo > s_hi:
        return None
    period_s = rng.randint(valid_s_lo, s_hi)
    min_m = _min_supercritical_ones(period_s)
    max_z = period_s - max(min_m, k_runs + 1)
    if max_z < k_runs:
        # Step to top length s_hi where 1s surplus is widest.
        period_s = s_hi
        min_m = _min_supercritical_ones(period_s)
        max_z = period_s - max(min_m, k_runs + 1)
        if max_z < k_runs:
            return None
    zeros_total = rng.randint(k_runs, max_z)
    ones_total = period_s - zeros_total
    r_cuts = tuple(sorted(rng.sample(range(1, zeros_total), k_runs - 1))) if k_runs > 1 else ()
    u_cuts = tuple(sorted(rng.sample(range(1, ones_total), k_runs)))
    r_parts = _cuts_to_runs(zeros_total, r_cuts)
    u_parts = _cuts_to_runs(ones_total, u_cuts)
    return tuple(chain.from_iterable(zip(u_parts, r_parts))) + (u_parts[-1],)


def _evaluate_ghost(
    runs: Tuple[int, ...],
    bits: int,
    horizon_bits: int,
    strict_ballot_only: bool,
) -> Tuple[bool, int, Dict[str, object] | None]:
    """Evaluate one supercritical Ghost without allocating huge dictionaries unless needed."""
    word = ParityWord.from_runs(runs, start_bit=1)
    period_s = word.length
    weight_m = word.ones
    if (3 ** weight_m) <= (1 << period_s):
        return (False, 0, None)
    if strict_ballot_only and not word.is_strict_ballot(multiplier=3):
        return (False, 0, None)
    ghost = Ghost(word=word, B=bits, horizon_bits=horizon_bits, c=1)
    z_val = ghost.z_mod_2K
    in_box = ghost.in_target_box
    log2_ratio = round((z_val / (1 << (bits + 1))) if z_val == 0 else math.log2(z_val) - (bits + 1), 4)
    dio_defect = round(abs(weight_m * _LOG3 - period_s * _LOG2), 6)
    pade_metric = round(
        -math.log(max(1e-300, 1.0 - math.exp(period_s * _LOG2 - weight_m * _LOG3))) / period_s,
        6,
    )
    summary: Dict[str, object] = {
        "B": bits,
        "K": horizon_bits,
        "k_runs": len(runs) // 2,
        "runs": list(runs),
        "S": period_s,
        "m": weight_m,
        "D_bit_length": ghost.D.bit_length(),
        "D_str": str(ghost.D) if ghost.D.bit_length() <= 160 else f"<{ghost.D.bit_length()}-bit int>",
        "z_mod_2K_str": str(z_val) if z_val.bit_length() <= 160 else f"<{z_val.bit_length()}-bit int>",
        "z_bit_length": z_val.bit_length(),
        "bits_above_box": log2_ratio,
        "supercrit_excess_bits": round(weight_m * (_LOG3 / _LOG2) - period_s, 4),
        "diophantine_defect": dio_defect,
        "pade_irrationality_metric": pade_metric,
        "in_target_box": in_box,
    }
    if in_box:
        summary["rational_value"] = str(ghost.rational_value) if period_s <= 60 else "rational_omitted"
        if HAS_SYMPY and period_s <= 80:
            summary["symbolic_breakdown"] = shifted_defect_symbolic(runs)
    return (True, z_val, summary)


def _merge_scan_stream(
    acc: Tuple[int, int, Tuple[Dict[str, object], ...], Tuple[Tuple[int, Dict[str, object]], ...]],
    runs: Tuple[int, ...],
    bits: int,
    horizon_bits: int,
    strict_ballot_only: bool,
    top_n: int = 5,
) -> Tuple[int, int, Tuple[Dict[str, object], ...], Tuple[Tuple[int, Dict[str, object]], ...]]:
    tested, hits_count, box_hits, near_misses = acc
    ok, z_val, info = _evaluate_ghost(runs, bits, horizon_bits, strict_ballot_only)
    if not ok or info is None:
        return acc
    next_tested = tested + 1
    if info["in_target_box"]:
        next_hits_count = hits_count + 1
        next_box_hits = box_hits + (info,) if len(box_hits) < 10 else box_hits
        return (next_tested, next_hits_count, next_box_hits, near_misses)
    if len(near_misses) < top_n or z_val < near_misses[-1][0]:
        updated = tuple(sorted(near_misses + ((z_val, info),), key=lambda kv: kv[0])[:top_n])
    else:
        updated = near_misses
    return (next_tested, hits_count, box_hits, updated)


@dataclass(frozen=True)
class GhostScanConfig:
    """Configuration for exhaustive + seeded sampled multi-run supercritical ghost scans."""

    bits_list: Tuple[int, ...] = (2, 3, 4)
    k_runs_list: Tuple[int, ...] = (1, 2, 3)
    exhaustive_cap: int = 35000
    sample_size: int = 3000
    seed: int = 42
    exhaustive_only: bool = False
    strict_ballot_only: bool = False


class GhostScanProbe(Probe):
    """Direction 3 probe extending `#580` from 1 zero-run to multi-run supercritical words."""

    @property
    def name(self) -> str:
        return "ghost_scan_probe"

    def run(self, config: GhostScanConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else GhostScanConfig()
        pairs = tuple(product(cfg.bits_list, cfg.k_runs_list))

        def _scan_pair(pair: Tuple[int, int]) -> Dict[str, object]:
            bits, k_runs = pair
            s_max = 20 * bits
            horizon_bits = 21 * bits
            full_comb = math.comb(s_max, 2 * k_runs + 1)
            s_exh = (
                s_max
                if full_comb <= cfg.exhaustive_cap
                else max(
                    filter(
                        lambda s: math.comb(s, 2 * k_runs + 1) <= cfg.exhaustive_cap,
                        range(2 * k_runs + 1, s_max + 1),
                    ),
                    default=2 * k_runs,
                )
            )
            full_exhaustive = s_exh >= s_max

            exh_stream = chain.from_iterable(
                map(
                    lambda s: _exhaustive_runs_for_length(s, k_runs),
                    range(2 * k_runs + 1, s_exh + 1),
                )
            )
            exh_tested, exh_hits, exh_box_hits, exh_near = reduce(
                lambda acc, runs: _merge_scan_stream(
                    acc, runs, bits, horizon_bits, cfg.strict_ballot_only
                ),
                exh_stream,
                (0, 0, (), ()),
            )

            samp_tested = 0
            samp_hits = 0
            samp_box_hits: Tuple[Dict[str, object], ...] = ()
            samp_near: Tuple[Tuple[int, Dict[str, object]], ...] = ()
            sampled_used = (not full_exhaustive) and (not cfg.exhaustive_only) and (cfg.sample_size > 0)

            if sampled_used:
                rng = random.Random(cfg.seed + 10007 * bits + 97 * k_runs)
                sampled_runs = tuple(
                    filter(
                        lambda r: r is not None,
                        map(
                            lambda _: _supercritical_k_run_word(rng, k_runs, s_exh + 1, s_max),
                            range(cfg.sample_size),
                        ),
                    )
                )
                samp_tested, samp_hits, samp_box_hits, samp_near = reduce(
                    lambda acc, runs: _merge_scan_stream(
                        acc, runs, bits, horizon_bits, cfg.strict_ballot_only
                    ),
                    sampled_runs,
                    (0, 0, (), ()),
                )

            all_hits = exh_hits + samp_hits
            all_box_hits = tuple(islice(exh_box_hits + samp_box_hits, 10))
            merged_near = tuple(
                map(
                    lambda kv: kv[1],
                    sorted(exh_near + samp_near, key=lambda kv: kv[0])[:5],
                )
            )
            regime = (
                "exhaustive_full"
                if full_exhaustive
                else ("hybrid_exhaustive_plus_sampled" if sampled_used else "exhaustive_capped_only")
            )
            return {
                "B": bits,
                "k_runs": k_runs,
                "S_max": s_max,
                "K": horizon_bits,
                "full_combinatorial_count": full_comb,
                "S_exhaustive_max": s_exh,
                "full_exhaustive": full_exhaustive,
                "sampled_used": sampled_used,
                "regime": regime,
                "exhaustive_supercritical_tested": exh_tested,
                "sampled_supercritical_tested": samp_tested,
                "total_supercritical_tested": exh_tested + samp_tested,
                "target_box_hits": all_hits,
                "box_hit_witnesses": list(all_box_hits),
                "closest_near_misses": list(merged_near),
            }

        pair_rows = tuple(map(_scan_pair, pairs))
        total_tested = sum(int(r["total_supercritical_tested"]) for r in pair_rows)
        total_hits = sum(int(r["target_box_hits"]) for r in pair_rows)
        all_exhaustive = all(bool(r["full_exhaustive"]) for r in pair_rows)
        any_sampled = any(bool(r["sampled_used"]) for r in pair_rows)

        if total_hits > 0:
            verdict = Verdict.KILLED
            evidence_mode = (
                "exhaustive_counterexample"
                if all_exhaustive
                else ("hybrid_counterexample" if any_sampled else "capped_exhaustive_counterexample")
            )
            all_witnesses = tuple(
                chain.from_iterable(map(lambda r: r["box_hit_witnesses"], pair_rows))
            )
            witnesses = tuple(islice(all_witnesses, 12))
        elif all_exhaustive:
            verdict = Verdict.PASSED
            evidence_mode = "exhaustive"
            witnesses = tuple(
                chain.from_iterable(map(lambda r: r["closest_near_misses"][:1], pair_rows))
            )
        else:
            verdict = Verdict.INCONCLUSIVE
            evidence_mode = "hybrid_exhaustive_and_sampled" if any_sampled else "exhaustive_capped"
            witnesses = tuple(
                chain.from_iterable(map(lambda r: r["closest_near_misses"][:1], pair_rows))
            )

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics={
                "bits_list": list(cfg.bits_list),
                "k_runs_list": list(cfg.k_runs_list),
                "exhaustive_cap": cfg.exhaustive_cap,
                "sample_size": cfg.sample_size,
                "strict_ballot_only": cfg.strict_ballot_only,
                "total_supercritical_tested": total_tested,
                "total_target_box_hits": total_hits,
                "all_regimes_exhaustive": all_exhaustive,
                "regimes": list(pair_rows),
            },
            witnesses=witnesses,
        )


__all__ = ["GhostScanConfig", "GhostScanProbe"]

# APAF Bioinformatics | ghosts.py | Approved | 2026-12-18
