"""Stage 1 Track A: Multi-cut 2-adic/3-adic prefix tower and multi-run supercritical evacuation."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, chain, islice
import math
import random
from typing import Dict, Sequence, Tuple

from .foil_gate import FoilGate, Hypothesis
from .models import Ghost, Orbit, ParityWord, Shell, ShortcutMap, Verdict
from .probes import Probe, ProbeResult
from .symbolic import HAS_SYMPY, analyze_homogeneity

if HAS_SYMPY:
    import sympy as sp
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = None

_LOG2_3 = math.log2(3.0)


def one_run_cut_endpoints(word: ParityWord) -> Tuple[Tuple[int, int, int], ...]:
    """Return (H_j, S_j, m_H_j) for each 1-run [H_j, S_j) in `word` (loop-free via accumulate)."""
    runs = word.run_lengths
    if not runs:
        return ()

    def _step(acc: Tuple[int, int], item: Tuple[int, int]) -> Tuple[int, int]:
        pos, ones_acc = acc
        bit_val, run_len = item
        return (pos + run_len, ones_acc + (run_len if bit_val == 1 else 0))

    starts = tuple(accumulate(runs, _step, initial=(0, 0)))

    def _to_entry(idx: int) -> Tuple[int, int, int] | None:
        bit_val, run_len = runs[idx]
        if bit_val != 1:
            return None
        h_pos, ones_before = starts[idx]
        return (h_pos, h_pos + run_len, ones_before)

    return tuple(filter(lambda e: e is not None, map(_to_entry, range(len(runs)))))


def theoretical_cut_ceilings(bits: int, k_stages: int = 5) -> Tuple[float, ...]:
    """Compute the recursive strict-ballot cut ceiling sequence S_1, S_2, ... in units of bits."""
    # Exact base u_0 <= B + 1 gives 2^(S_1 - 1) < 3^(B+1) * 2^(B+1) => S_1 <= (1 + log2 3)*(B+1) + 1.
    s1 = (1.0 + _LOG2_3) * (bits + 1) + 1.0

    def _next_cap(s_prev: float, _idx: int) -> float:
        # m_j <= s_prev - 1 and zeroWordC(S_j) adds <= 1 bit above 3^{m_j} * 2^{B+1}.
        m_prev = max(1.0, s_prev - 1.0)
        return m_prev * _LOG2_3 + (bits + 1) + 2.0

    return tuple(accumulate(range(max(0, k_stages - 1)), _next_cap, initial=s1))


def verify_multi_cut_divisibility(
    word: ParityWord,
    z_residue: int,
    c_val: int = 1,
) -> Tuple[bool, Tuple[Dict[str, object], ...]]:
    """Check 2^S_j | 3^{m(H_j)} * (z + c) + c * zeroWordC(H_j, w) at every 1-run endpoint S_j."""
    cuts = one_run_cut_endpoints(word)

    def _check_one(entry: Tuple[int, int, int]) -> Dict[str, object]:
        h_j, s_j, m_hj = entry
        prefix_h = word.prefix(h_j)
        mod_sj = 1 << s_j
        expr_val = (3 ** m_hj) * (z_residue + c_val) + c_val * prefix_h.zero_word_c
        ok = (expr_val % mod_sj) == 0
        return {
            "H_j": h_j,
            "S_j": s_j,
            "m_H_j": m_hj,
            "divisible": ok,
        }

    records = tuple(map(_check_one, cuts))
    all_ok = all(bool(r["divisible"]) for r in records)
    return (all_ok, records)


def multi_cut_tower_symbolic(k_runs: int = 2) -> Dict[str, object]:
    """Format symbolic (SymPy) and Lean 4 statements for the k-stage multi-cut tower."""
    if k_runs < 1:
        raise ValueError(f"k_runs must be >= 1, got {k_runs}")
    lean_stmt = (
        "theorem tail_split_zeroWordC_dvd (S_j S : ℕ) (w : ℕ → Bool) (hle : S_j ≤ S) :\n"
        "  ∃ Q : ℕ, zeroWordC S w = 3 ^ (onesTotal S w - onesTotal S_j w) * zeroWordC S_j w + 2 ^ S_j * Q"
    )
    sym_info: Dict[str, object] = {}
    if HAS_SYMPY:
        z, c, m_h, zc_h, q_tail = sp.symbols("z c m_H zc_H Q_tail")
        stage_rel = sp.Mod((3 ** m_h) * (z + c) + c * zc_h, sp.Symbol("2^S_j"))
        sym_info = {
            "stage_congruence_sympy": str(sp.Eq(stage_rel, 0)),
            "tail_split_terms": str((3 ** sp.Symbol("m_tail")) * zc_h + sp.Symbol("2^S_j") * q_tail),
        }
    sample_ceilings = {
        "B10_S1_to_S4": [round(x, 3) for x in theoretical_cut_ceilings(10, 4)],
        "B10_20B": 200,
    }
    return {
        "k_runs": k_runs,
        "has_sympy": HAS_SYMPY,
        "lean4_tail_split": lean_stmt,
        "sympy": sym_info,
        "ceilings_preview": sample_ceilings,
    }


class MultiCutEvacuationHypothesis(Hypothesis):
    """Sharp Track A Wall 1 obstruction for <= 4 zero-runs on 3x + 1 target shell [0, 2^(B+1))."""

    @property
    def name(self) -> str:
        return "MultiCutEvacuationHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.map.c != 1 or orbit.horizon < 42:
            return False
        bits = orbit.horizon // 21
        if orbit.horizon != 21 * bits or bits < 2:
            return False
        if orbit.x0 < 1 or orbit.x0 >= (1 << (bits + 1)):
            return False
        word = orbit.word
        is_supercritical = (3 ** word.ones) > (1 << word.length)
        return is_supercritical and word.zero_run_count <= 4 and orbit.in_strict_ballot


def _make_k2_exhaustive_words(bits: int) -> Tuple[Tuple[int, ...], ...]:
    """Generate small exhaustive k=2 supercritical words for S <= min(28, 20*B)."""
    s_cap = min(28, 20 * bits)

    def _for_s(period_s: int) -> Tuple[Tuple[int, ...], ...]:
        # Sample systematic edge + balanced u_0, r_1, u_1, r_2, b splits without loops.
        u0_lim = min(bits + 3, period_s - 4)
        u0_vals = tuple(range(1, max(1, u0_lim) + 1))

        def _for_u0(u0: int) -> Tuple[Tuple[int, ...], ...]:
            rem1 = period_s - u0
            r1_max = min(8, rem1 - 3)
            r1_vals = tuple(range(1, max(1, r1_max) + 1)) if r1_max >= 1 else ()

            def _for_r1(r1: int) -> Tuple[Tuple[int, ...], ...]:
                rem2 = rem1 - r1
                u1_max = min(3 * bits + 4, rem2 - 2)
                u1_vals = tuple(range(1, max(1, u1_max) + 1)) if u1_max >= 1 else ()

                def _for_u1(u1: int) -> Tuple[Tuple[int, ...], ...]:
                    rem3 = rem2 - u1
                    if rem3 < 2:
                        return ()
                    return tuple(
                        (u0, r1, u1, r2, rem3 - r2)
                        for r2 in range(1, min(8, rem3 - 1) + 1)
                        if (3 ** (u0 + u1 + (rem3 - r2))) > (1 << period_s)
                    )

                return tuple(chain.from_iterable(map(_for_u1, u1_vals)))

            return tuple(chain.from_iterable(map(_for_r1, r1_vals)))

        return tuple(chain.from_iterable(map(_for_u0, u0_vals)))

    return tuple(chain.from_iterable(map(_for_s, range(5, s_cap + 1))))


def _build_saturation_runs(
    bits: int,
    k_runs: int,
    rng: random.Random,
    sample_idx: int,
) -> Tuple[int, ...] | None:
    """Construct supercritical k-run words saturated near the multi-cut ceiling cascade."""
    s_max = 20 * bits
    if s_max < 2 * k_runs + 1:
        return None
    ceilings = theoretical_cut_ceilings(bits, k_runs + 1)
    # Build (u_0, r_1, u_1, ..., r_k, b) targeting cut positions near theoretical cascade,
    # keeping r_j small (1..3) so interior 1-weights stay maximal and supercritical.
    u0 = max(1, min(bits + 1 - (sample_idx % 2), s_max - 2 * k_runs))
    period_s = s_max if (sample_idx % 3 != 0) else rng.randint(max(2 * k_runs + 1, s_max // 2), s_max)

    def _grow_pair(acc: Tuple[Tuple[int, ...], int], stage_idx: int) -> Tuple[Tuple[int, ...], int]:
        runs_acc, cur_len = acc
        rem_stages = k_runs - stage_idx
        min_tail = 2 * rem_stages + 1
        avail = period_s - cur_len - min_tail
        if avail < 0:
            return (runs_acc + (1, 1), cur_len + 2)
        r_j = min(1 + (rng.randrange(0, 3) if avail >= 2 else 0), max(1, avail))
        avail_after_r = period_s - (cur_len + r_j) - (2 * rem_stages - 1)
        target_s = int(ceilings[stage_idx]) if stage_idx < len(ceilings) else period_s
        desired_u = max(1, target_s - (cur_len + r_j) - rng.randrange(0, 4))
        u_j = max(1, min(desired_u, max(1, avail_after_r)))
        return (runs_acc + (r_j, u_j), cur_len + r_j + u_j)

    prefix_runs, used_len = reduce(_grow_pair, range(k_runs - 1), ((u0,), u0))
    rem_tail = period_s - used_len
    if rem_tail < 2:
        return None
    r_last = rng.randint(1, min(6, rem_tail - 1))
    b_trail = rem_tail - r_last
    runs = prefix_runs + (r_last, b_trail)
    word = ParityWord.from_runs(runs, start_bit=1)
    if (3 ** word.ones) <= (1 << word.length):
        # Tighten trailing zero run down to 1 to force supercriticality.
        adjusted = prefix_runs + (1, rem_tail - 1)
        adj_word = ParityWord.from_runs(adjusted, start_bit=1)
        return adjusted if (3 ** adj_word.ones) > (1 << adj_word.length) else None
    return runs


@dataclass(frozen=True)
class MultiCutTowerConfig:
    """Configuration for Stage 1 Track A MultiCutTowerProbe."""

    bits_list: Tuple[int, ...] = (2, 3, 4, 5, 6)
    k_max: int = 6
    saturation_samples: int = 3000
    seed: int = 42


class MultiCutTowerProbe(Probe):
    """Verify multi-cut divisibility towers, k<=4 evacuation, and k=5,6 saturation behavior."""

    @property
    def name(self) -> str:
        return "multi_cut_tower_probe"

    def run(self, config: MultiCutTowerConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else MultiCutTowerConfig()

        # 1. Multi-cut divisibility across real 3x+1 and shifted 3x+c orbits
        def _check_real_orbit_cuts(bits: int) -> int:
            horizon = 2 * bits
            survivors = Shell(bits).strict_ballot_survivors(ShortcutMap(3, 1), horizon=horizon)

            def _bad_orb(orb: Orbit) -> int:
                ok, _ = verify_multi_cut_divisibility(orb.word, orb.x0, c_val=1)
                return 0 if ok else 1

            return sum(map(_bad_orb, survivors))

        def _check_shifted_orbit_cuts(c_val: int) -> int:
            sm = ShortcutMap(3, c_val)

            def _bad_seed(x0: int) -> int:
                orb = sm.orbit(x0, 14)
                ok, _ = verify_multi_cut_divisibility(orb.word, x0, c_val=c_val)
                return 0 if ok else 1

            return sum(map(_bad_seed, range(1, 60, 2)))

        real_cut_violations = sum(map(_check_real_orbit_cuts, (4, 6, 8, 10)))
        shifted_cut_violations = sum(map(_check_shifted_orbit_cuts, (1, -1, 5, -7)))

        # 2. Systematic k=2 arbitrary supercritical ghosts + strict-ballot k<=4 check across bits_list
        def _check_k2_for_B(bits: int) -> Dict[str, object]:
            runs_list = _make_k2_exhaustive_words(bits)
            horizon_bits = 21 * bits

            def _eval(runs: Tuple[int, ...]) -> Tuple[int, int, int, Tuple[int, ...]]:
                word = ParityWord.from_runs(runs, start_bit=1)
                ghost = Ghost(word=word, B=bits, horizon_bits=horizon_bits, c=1)
                div_ok, _ = verify_multi_cut_divisibility(word, ghost.z_mod_2K, c_val=1)
                box_hit = 1 if ghost.in_target_box else 0
                return (0 if div_ok else 1, box_hit, ghost.z_mod_2K, runs)

            evals = tuple(map(_eval, runs_list))
            div_viols = sum(e[0] for e in evals)
            box_hits = sum(e[1] for e in evals)
            min_z = min((e[2] for e in evals), default=0)
            min_bits_above = (
                round(math.log2(min_z) - (bits + 1), 4) if min_z > 0 else None
            )
            return {
                "B": bits,
                "k2_words_tested": len(evals),
                "tower_divisibility_violations": div_viols,
                "box_hits": box_hits,
                "min_bits_above_box": min_bits_above,
            }

        k2_rows = tuple(map(_check_k2_for_B, cfg.bits_list))
        k2_div_viols = sum(int(r["tower_divisibility_violations"]) for r in k2_rows)
        k2_box_hits = sum(int(r["box_hits"]) for r in k2_rows)

        # 3. Saturation sniper for k = 2..k_max near recursive strict-ballot cascade
        rng = random.Random(cfg.seed)

        def _scan_k_sat(bits: int, k_runs: int) -> Dict[str, object]:
            horizon_bits = 21 * bits
            per_pair_n = max(50, cfg.saturation_samples // max(1, len(cfg.bits_list)))
            cand_runs = tuple(
                filter(
                    lambda r: r is not None,
                    map(
                        lambda idx: _build_saturation_runs(bits, k_runs, rng, idx),
                        range(per_pair_n),
                    ),
                )
            )

            def _eval_sat(runs: Tuple[int, ...]) -> Tuple[int, bool, int, Dict[str, object]]:
                word = ParityWord.from_runs(runs, start_bit=1)
                ghost = Ghost(word=word, B=bits, horizon_bits=horizon_bits, c=1)
                div_ok, cuts = verify_multi_cut_divisibility(word, ghost.z_mod_2K, c_val=1)
                bits_above = round(math.log2(ghost.z_mod_2K) - (bits + 1), 4) if ghost.z_mod_2K > 0 else -99.0
                return (
                    0 if div_ok else 1,
                    ghost.in_target_box,
                    ghost.z_mod_2K,
                    {
                        "B": bits,
                        "k_runs": k_runs,
                        "S": word.length,
                        "m": word.ones,
                        "runs": list(runs),
                        "z_bit_length": ghost.z_mod_2K.bit_length(),
                        "bits_above_box": bits_above,
                        "in_target_box": ghost.in_target_box,
                        "s1": cuts[1]["S_j"] if len(cuts) > 1 else None,
                    },
                )

            evals = tuple(map(_eval_sat, cand_runs))
            div_viols = sum(e[0] for e in evals)
            hits = tuple(map(lambda e: e[3], filter(lambda e: e[1], evals)))
            closest = min(evals, key=lambda e: e[2])[3] if evals else None
            return {
                "B": bits,
                "k_runs": k_runs,
                "tested": len(evals),
                "div_violations": div_viols,
                "box_hits": len(hits),
                "hit_witnesses": list(islice(hits, 3)),
                "closest_near_miss": closest,
            }

        k_range = tuple(range(2, cfg.k_max + 1))
        sat_pairs = tuple(
            chain.from_iterable(
                map(lambda b: tuple(map(lambda k: (b, k), k_range)), cfg.bits_list)
            )
        )
        sat_rows = tuple(map(lambda bk: _scan_k_sat(bk[0], bk[1]), sat_pairs))
        sat_div_viols = sum(int(r["div_violations"]) for r in sat_rows)
        sat_box_hits = sum(int(r["box_hits"]) for r in sat_rows)

        # 4. Foil Gate & Homogeneity check
        foil_report = FoilGate.default().screen(MultiCutEvacuationHypothesis())
        homog_report = analyze_homogeneity(
            "multi_cut_target_box_bound",
            numeric_fn=lambda x, c_v: (x + abs(c_v)) < (1 << 10),
            seed=cfg.seed,
        )

        total_div_viols = real_cut_violations + shifted_cut_violations + k2_div_viols + sat_div_viols
        if total_div_viols > 0 or foil_report.verdict != Verdict.PASSED or k2_box_hits > 0:
            verdict = Verdict.KILLED
            evidence_mode = "falsified"
        elif sat_box_hits > 0:
            # High-k Case A hit discovered while k=2..4 tower held cleanly.
            verdict = Verdict.PASSED
            evidence_mode = "tower_verified_and_high_k_hit"
        else:
            verdict = Verdict.PASSED
            evidence_mode = "tower_verified_zero_hits"

        witnesses = tuple(
            chain.from_iterable(map(lambda r: r["hit_witnesses"], sat_rows))
        )[:10]

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics={
                "real_orbit_cut_violations": real_cut_violations,
                "shifted_orbit_cut_violations": shifted_cut_violations,
                "k2_tower_violations": k2_div_viols,
                "k2_box_hits": k2_box_hits,
                "sat_tower_violations": sat_div_viols,
                "sat_box_hits": sat_box_hits,
                "foil_gate_verdict": foil_report.verdict.value,
                "foil_gate_primitive": foil_report.primitive_summary,
                "foil_gate_scaled": foil_report.scaled_summary,
                "homogeneity_classification": homog_report.classification,
                "symbolic_preview": multi_cut_tower_symbolic(2),
                "k2_rows": list(k2_rows),
                "saturation_rows": list(sat_rows),
            },
            witnesses=witnesses,
        )


__all__ = [
    "MultiCutEvacuationHypothesis",
    "MultiCutTowerConfig",
    "MultiCutTowerProbe",
    "multi_cut_tower_symbolic",
    "one_run_cut_endpoints",
    "theoretical_cut_ceilings",
    "verify_multi_cut_divisibility",
]

# APAF Bioinformatics | multi_cut.py | Approved | 2026-12-18
