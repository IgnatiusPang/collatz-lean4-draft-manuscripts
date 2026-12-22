"""Three-pillar Wall 1 Round 5 campaign: Hamming/MacWilliams, exact Delsarte LP, and Reed-Muller.

Pillar 1 (`HammingMacWilliamsEngine`):
  Computes exact integer FWHT autocorrelation, exact `Fraction` Hamming distance distributions
  `A_j`, weight distributions `W_j`, MacWilliams/Krawtchouk duals `A'_k`, and `3 x 3` `mod 16`
  coset split distributions `B_{a, b}(j_2)` / `A_{j_1, j_2}` across `9` maps, bitwise
  complements `~q`, and `mod 16`-matched random controls (`3` seeds averaged).

Pillar 2 (`DelsarteLPBoundsEngine`):
  Solves exact `Fraction`-certified Delsarte LP upper bounds via dual rescaling across
  `D4` (`d_min` + `j = n`), `D1` (all observed zero distances), `D2` (product-scheme
  `H(3, 2) x H(n - 3, 2)` with `Q_3` coset-mass cuts), `D3_sum` (sum of per-coset `D1` bounds),
  and `D3_block` (coupled `3 x 3` block-Krawtchouk LP with `11` linear PSD test-vector cuts).

Pillar 3 (`ReedMullerCosetEngine`):
  Evaluates exact `RM(1, B - 1)` / `RM(2, B - 1)` superset-zeta syndromes, ANF tails,
  Walsh `L^1`/`L^4`/3-sum moments, `GA(n, 2)`-invariant `RM(2, n)` derivative-coset Carlet
  `NL_2^{lb}` spectra, plus dominant apex-coset stripped `RM(1, B - 4)` / `RM(2, B - 4)` spectra.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, combinations
from typing import Dict, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import (
    popcount_int,
    sample_mod16_matched_random_cone,
    strict_ballot_survivor_cone,
)
from .coding_delsarte_ops import (
    HAS_NUMPY_SCIPY,
    HAS_SYMPY,
    complement_code,
    f2_superset_syndrome,
    hamming_distance_and_macwilliams,
    krawtchouk_matrix_int,
    mod16_coset_split_distances,
    rm1_rm2_coset_syndrome_spectrum,
    solve_delsarte_coset_block_exact_frac,
    solve_delsarte_d1_exact_frac,
    solve_delsarte_mod16_split_exact_frac,
    zs_to_codewords,
)
from .overnight_common import MAP_SPECS_9
from .round_triage_common import BaseRoundTriageAnalyzer, BaseSymbolicTriageEngine, mean_float

if HAS_SYMPY:
    from sympy import Matrix as _sp_Matrix
else:  # pragma: no cover - verified via dual-interpreter runs
    _sp_Matrix = None  # type: ignore[assignment]

CODING_DELSARTE_MODE_CHOICES: Tuple[str, ...] = ("symbolic", "hamming-mw", "delsarte-lp", "reed-muller", "all")

_FOIL_KEYS_9: Tuple[str, ...] = (
    "3x-1_raw", "3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23", "3x+25", "5x+1", "mod16_rand",
)
_HORIZON_SCHEDULE: Tuple[int, ...] = (6, 10, 14, 18, 24, 36, 48, 60, 72)
_B_SCHEDULE: Tuple[int, ...] = (8, 10, 12, 14)

_P1_METRICS: Tuple[str, ...] = (
    "d_min", "d_max", "n_missing_dists", "mean_dist", "std_dist",
    "dual_dist", "dual_max_nz_k", "dual_high_tail_ratio", "a_pair_norm",
)
_P2_METRICS: Tuple[str, ...] = (
    "d4_ratio", "d1_ratio", "d2_ratio", "d3_sum_ratio", "d3_block_ratio",
)
_P3_INV_METRICS: Tuple[str, ...] = (
    "rm1_nontriv_max_bias", "rm1_walsh_l1_norm", "rm1_walsh_l4_norm",
    "rm1_max_3sum_norm", "rm2_carlet_nl2_lb_ratio", "rm2_deriv_nl1_mean_ratio",
    "rm2_deriv_max_bias_ratio", "rm2_deriv_u3_proxy",
)
_P3_NONINV_METRICS: Tuple[str, ...] = (
    "rm1_syn_density", "rm2_syn_density", "syn_wt1_density", "syn_wt2_density",
    "rm1_anf_tail_density", "rm2_anf_tail_density",
)

__all__ = (
    "CODING_DELSARTE_MODE_CHOICES",
    "CodingDelsarteAnalyzer",
    "CodingDelsarteConfig",
    "CodingDelsarteSymbolicEngine",
    "CodingDelsarteSymbolicResult",
    "DelsarteLPBoundsEngine",
    "HammingMacWilliamsEngine",
    "ReedMullerCosetEngine",
)


@dataclass(frozen=True)
class CodingDelsarteConfig:
    """Configuration for the 3-pillar Round 5 Krawtchouk/MacWilliams/Delsarte/RM campaign."""

    mode: str = "all"
    max_b: int = 14
    min_pos_surv: int = 5
    seed: int = 42


def _build_slice_cache(max_b: int, min_pos_surv: int, seed: int) -> Tuple[Dict[str, object], ...]:
    b_list = tuple(filter(lambda b: b <= max_b, _B_SCHEDULE))
    pairs = tuple(chain.from_iterable(map(lambda b: tuple(map(lambda lh: (b, lh), _HORIZON_SCHEDULE)), b_list)))

    def _make_entry(bl: Tuple[int, int]) -> Optional[Dict[str, object]]:
        bits_b, horizon_l = bl
        pos_zs = strict_ballot_survivor_cone(3, 1, bits_b, horizon_l, excise_cycles=True)
        if len(pos_zs) < min_pos_surv:
            return None
        n_bits = bits_b - 1
        qs_by_map = dict(
            map(
                lambda spec: (
                    spec[0],
                    zs_to_codewords(
                        pos_zs
                        if spec[0] == "3x+1"
                        else strict_ballot_survivor_cone(spec[1], spec[2], bits_b, horizon_l, excise_cycles=spec[3])
                    ),
                ),
                MAP_SPECS_9,
            )
        )
        qs_by_map["3x+1_comp"] = complement_code(qs_by_map["3x+1"], n_bits)
        qs_by_map["3x-1_exc_comp"] = complement_code(qs_by_map["3x-1_exc"], n_bits)
        rnd_qs = tuple(
            map(
                lambda sd: zs_to_codewords(sample_mod16_matched_random_cone(pos_zs, bits_b, seed + bits_b * 1000 + horizon_l * 10 + sd)),
                (0, 1, 2),
            )
        )
        return {
            "bits_b": bits_b,
            "n_bits": n_bits,
            "horizon_l": horizon_l,
            "unwrapped": horizon_l > bits_b,
            "n_pos_surv": len(pos_zs),
            "qs_by_map": qs_by_map,
            "rnd_qs": rnd_qs,
        }

    return tuple(filter(lambda e: e is not None, map(_make_entry, pairs)))  # type: ignore[return-value]


def _avg_metric_dicts(dicts: Sequence[Dict[str, object]], keys: Sequence[str]) -> Dict[str, object]:
    out: Dict[str, object] = {}
    out.update(map(lambda k: (k, round(mean_float(tuple(map(lambda d: float(d.get(k, 0.0)), dicts))), 6)), keys))  # type: ignore[arg-type]
    return out


def _strict_sep_across(slices: Sequence[Dict[str, object]], metric_keys: Sequence[str]) -> Tuple[str, ...]:
    def _sep_one(sl: Dict[str, object], mk: str) -> bool:
        mp: Dict[str, Dict[str, object]] = sl["maps"]  # type: ignore[assignment]
        pv = mp["3x+1"].get(mk)
        if pv is None:
            return False
        fvs = tuple(map(lambda k: mp[k].get(mk), _FOIL_KEYS_9))
        if any(map(lambda v: v is None, fvs)):
            return False
        pf = float(pv)  # type: ignore[arg-type]
        ff = tuple(map(float, fvs))  # type: ignore[arg-type]
        return pf < min(ff) - 1e-6 or pf > max(ff) + 1e-6

    return tuple(filter(lambda mk: bool(slices) and all(map(lambda s: _sep_one(s, mk), slices)), metric_keys))


def _strip_heavy_hm(hm: Dict[str, object]) -> Dict[str, object]:
    return {
        "empty": bool(hm.get("empty", False)),
        "code_size": int(hm.get("code_size", 0)),  # type: ignore[arg-type]
        "d_min": hm.get("d_min", 0),
        "d_max": hm.get("d_max", 0),
        "n_missing_dists": hm.get("n_missing_dists", 0),
        "missing_dists": hm.get("missing_dists", ()),
        "mean_dist": hm.get("mean_dist", 0.0),
        "std_dist": hm.get("std_dist", 0.0),
        "dual_dist": hm.get("dual_dist", 0),
        "dual_max_nz_k": hm.get("dual_max_nz_k", 0),
        "dual_high_tail_ratio": hm.get("dual_high_tail_ratio", 0.0),
        "a_pair_norm": hm.get("a_pair_norm", 0.0),
        "a_float": hm.get("a_float", ()),
        "ap_float": hm.get("ap_float", ()),
        "exact_viols": int(hm.get("exact_viols", 0)),  # type: ignore[arg-type]
    }


def _compute_hm_and_split(entry: Dict[str, object], k_cache: Dict[int, Tuple[Tuple[int, ...], ...]]) -> Tuple[Dict[str, Dict[str, object]], Tuple[Dict[str, object], ...], Dict[str, Dict[str, object]], Tuple[Dict[str, object], ...]]:
    n_bits = int(entry["n_bits"])  # type: ignore[arg-type]
    km = k_cache[n_bits]
    qs_map: Dict[str, Tuple[int, ...]] = entry["qs_by_map"]  # type: ignore[assignment]
    hm_map = dict(map(lambda kv: (kv[0], hamming_distance_and_macwilliams(kv[1], n_bits, k_mat=km)), qs_map.items()))
    sp_map = dict(
        map(
            lambda kv: (kv[0], mod16_coset_split_distances(kv[1], n_bits, full_p_counts=hm_map[kv[0]].get("p_counts"))),  # type: ignore[arg-type]
            qs_map.items(),
        )
    )
    rnd_qs: Tuple[Tuple[int, ...], ...] = entry["rnd_qs"]  # type: ignore[assignment]
    hm_rnd = tuple(map(lambda q: hamming_distance_and_macwilliams(q, n_bits, k_mat=km), rnd_qs))
    sp_rnd = tuple(map(lambda qh: mod16_coset_split_distances(qh[0], n_bits, full_p_counts=qh[1].get("p_counts")), zip(rnd_qs, hm_rnd)))  # type: ignore[arg-type]
    return (hm_map, hm_rnd, sp_map, sp_rnd)


class HammingMacWilliamsEngine:
    """Pillar 1: exact integer FWHT autocorrelation, `A_j`, `A'_k`, and `mod 16` split distances."""

    def __init__(self, slice_cache: Tuple[Dict[str, object], ...]) -> None:
        self.slice_cache = slice_cache

    def run(
        self,
        precomputed: Optional[Sequence[Tuple[Dict[str, Dict[str, object]], Tuple[Dict[str, object], ...], Dict[str, Dict[str, object]], Tuple[Dict[str, object], ...]]]] = None,
    ) -> Dict[str, object]:
        k_cache = dict(map(lambda b: (b - 1, krawtchouk_matrix_int(b - 1)), _B_SCHEDULE))

        def _audit(idx_e: Tuple[int, Dict[str, object]]) -> Dict[str, object]:
            idx, entry = idx_e
            hm_map, hm_rnd, sp_map, sp_rnd = precomputed[idx] if precomputed is not None else _compute_hm_and_split(entry, k_cache)
            rows = dict(map(lambda kv: (kv[0], {**_strip_heavy_hm(kv[1]), "dom_coset_frac": sp_map[kv[0]].get("dom_coset_frac", 0.0), "split_supported": bool(sp_map[kv[0]].get("supported", False))}), hm_map.items()))
            rnd_avg = _avg_metric_dicts(hm_rnd, _P1_METRICS)
            rnd_avg["code_size"] = entry["n_pos_surv"]
            rnd_avg["dom_coset_frac"] = round(mean_float(tuple(map(lambda s: float(s.get("dom_coset_frac", 0.0)), sp_rnd))), 6)  # type: ignore[arg-type]
            rows["mod16_rand"] = rnd_avg
            # Exact complement isometry checks on 3x+1 and 3x-1_exc.
            compl_v = (
                int(hm_map["3x+1"].get("a_frac") != hm_map["3x+1_comp"].get("a_frac"))
                + int(hm_map["3x+1"].get("ap_frac") != hm_map["3x+1_comp"].get("ap_frac"))
                + int(hm_map["3x-1_exc"].get("a_frac") != hm_map["3x-1_exc_comp"].get("a_frac"))
                + int(hm_map["3x-1_exc"].get("ap_frac") != hm_map["3x-1_exc_comp"].get("ap_frac"))
            )
            exact_v = (
                sum(map(lambda d: int(d.get("exact_viols", 0)), hm_map.values()))  # type: ignore[arg-type]
                + sum(map(lambda d: int(d.get("exact_viols", 0)), hm_rnd))  # type: ignore[arg-type]
                + sum(map(lambda d: int(d.get("exact_viols", 0)), sp_map.values()))  # type: ignore[arg-type]
                + sum(map(lambda d: int(d.get("exact_viols", 0)), sp_rnd))  # type: ignore[arg-type]
            )
            return {
                "bits_b": entry["bits_b"],
                "n_bits": entry["n_bits"],
                "horizon_l": entry["horizon_l"],
                "unwrapped": entry["unwrapped"],
                "n_pos_surv": entry["n_pos_surv"],
                "maps": rows,
                "complement_invariance_viols": compl_v,
                "exact_viols": exact_v + compl_v,
            }

        slices = tuple(map(_audit, enumerate(self.slice_cache)))
        late_unw = tuple(filter(lambda s: bool(s["unwrapped"]) and int(s["horizon_l"]) >= 14, slices))  # type: ignore[arg-type]
        always_sep = _strict_sep_across(late_unw, _P1_METRICS)
        return {
            "n_slices": len(slices),
            "n_late_unwrapped": len(late_unw),
            "slices": slices,
            "always_separated_metrics": always_sep,
            "complement_invariance_viols": sum(map(lambda s: int(s["complement_invariance_viols"]), slices)),  # type: ignore[arg-type]
            "exact_viols": sum(map(lambda s: int(s["exact_viols"]), slices)),  # type: ignore[arg-type]
            "survived": len(always_sep) > 0,
        }


class DelsarteLPBoundsEngine:
    """Pillar 2: exact `Fraction`-certified Delsarte LP bounds (`D4`, `D1`, `D2`, `D3_sum`, `D3_block`)."""

    def __init__(self, slice_cache: Tuple[Dict[str, object], ...]) -> None:
        self.slice_cache = slice_cache

    def _solve_one_code(
        self,
        n_bits: int,
        hm: Dict[str, object],
        sp: Dict[str, object],
        km: Tuple[Tuple[int, ...], ...],
    ) -> Dict[str, object]:
        m_sz = int(hm.get("code_size", 0))  # type: ignore[arg-type]
        if m_sz <= 1 or not HAS_NUMPY_SCIPY:
            return {"code_size": m_sz, "skipped": not HAS_NUMPY_SCIPY, "dual_viols": 0, "primal_viols": 0, "bound_viols": 0}
        d_min = int(hm["d_min"])  # type: ignore[arg-type]
        forb_d4 = tuple(range(1, d_min)) + (n_bits,)
        d4 = solve_delsarte_d1_exact_frac(n_bits, forb_d4, m_sz, actual_a_frac=hm["a_frac"], k_mat=km)  # type: ignore[arg-type]
        d1 = solve_delsarte_d1_exact_frac(n_bits, hm["missing_dists"], m_sz, actual_a_frac=hm["a_frac"], k_mat=km)  # type: ignore[arg-type]
        d2 = solve_delsarte_mod16_split_exact_frac(n_bits, sp, m_sz)
        d3 = solve_delsarte_coset_block_exact_frac(n_bits, sp, m_sz)
        all_res = (d4, d1, d2, d3)
        dual_v = sum(map(lambda r: int(not bool(r.get("dual_valid", True))), all_res))
        prim_v = sum(map(lambda r: int(r.get("primal_viols", 0)), all_res))  # type: ignore[arg-type]
        bnd_v = sum(map(lambda r: int(r.get("bound_viols", 0)), all_res))  # type: ignore[arg-type]
        return {
            "code_size": m_sz,
            "skipped": False,
            "d4_bound": d4.get("bound_float"),
            "d4_ratio": d4.get("tightness_ratio"),
            "d4_frac": d4.get("bound_frac_str"),
            "d1_bound": d1.get("bound_float"),
            "d1_ratio": d1.get("tightness_ratio"),
            "d1_frac": d1.get("bound_frac_str"),
            "d2_bound": d2.get("bound_float") if not d2.get("skipped") else None,
            "d2_ratio": d2.get("tightness_ratio") if not d2.get("skipped") else None,
            "d2_frac": d2.get("bound_frac_str") if not d2.get("skipped") else None,
            "d3_sum_bound": d3.get("d3_sum_float") if not d3.get("skipped") else None,
            "d3_sum_ratio": d3.get("d3_sum_ratio") if not d3.get("skipped") else None,
            "d3_block_bound": d3.get("bound_float") if not d3.get("skipped") else None,
            "d3_block_ratio": d3.get("tightness_ratio") if not d3.get("skipped") else None,
            "d3_block_frac": d3.get("bound_frac_str") if not d3.get("skipped") else None,
            "dual_viols": dual_v,
            "primal_viols": prim_v,
            "bound_viols": bnd_v,
        }

    def run(
        self,
        precomputed: Optional[Sequence[Tuple[Dict[str, Dict[str, object]], Tuple[Dict[str, object], ...], Dict[str, Dict[str, object]], Tuple[Dict[str, object], ...]]]] = None,
    ) -> Dict[str, object]:
        k_cache = dict(map(lambda b: (b - 1, krawtchouk_matrix_int(b - 1)), _B_SCHEDULE))

        def _audit(idx_e: Tuple[int, Dict[str, object]]) -> Dict[str, object]:
            idx, entry = idx_e
            n_bits = int(entry["n_bits"])  # type: ignore[arg-type]
            km = k_cache[n_bits]
            hm_map, hm_rnd, sp_map, sp_rnd = precomputed[idx] if precomputed is not None else _compute_hm_and_split(entry, k_cache)
            rows = dict(map(lambda kv: (kv[0], self._solve_one_code(n_bits, kv[1], sp_map[kv[0]], km)), hm_map.items()))
            rnd_sols = tuple(map(lambda hs: self._solve_one_code(n_bits, hs[0], hs[1], km), zip(hm_rnd, sp_rnd)))
            rnd_avg: Dict[str, object] = {"code_size": entry["n_pos_surv"], "skipped": not HAS_NUMPY_SCIPY}
            if HAS_NUMPY_SCIPY:
                rnd_avg.update(
                    map(
                        lambda k: (
                            k,
                            round(mean_float(tuple(map(lambda d: float(d[k]), filter(lambda d: d.get(k) is not None, rnd_sols)))), 6)  # type: ignore[arg-type]
                            if any(map(lambda d: d.get(k) is not None, rnd_sols))
                            else None,
                        ),
                        _P2_METRICS,
                    )
                )
            rows["mod16_rand"] = rnd_avg
            compl_v = (
                int(rows["3x+1"].get("d1_frac") != rows["3x+1_comp"].get("d1_frac"))
                + int(rows["3x+1"].get("d4_frac") != rows["3x+1_comp"].get("d4_frac"))
            ) if HAS_NUMPY_SCIPY else 0
            dual_v = sum(map(lambda r: int(r.get("dual_viols", 0)), rows.values())) + sum(map(lambda r: int(r.get("dual_viols", 0)), rnd_sols))  # type: ignore[arg-type]
            prim_v = sum(map(lambda r: int(r.get("primal_viols", 0)), rows.values())) + sum(map(lambda r: int(r.get("primal_viols", 0)), rnd_sols))  # type: ignore[arg-type]
            bnd_v = sum(map(lambda r: int(r.get("bound_viols", 0)), rows.values())) + sum(map(lambda r: int(r.get("bound_viols", 0)), rnd_sols))  # type: ignore[arg-type]
            return {
                "bits_b": entry["bits_b"],
                "n_bits": n_bits,
                "horizon_l": entry["horizon_l"],
                "unwrapped": entry["unwrapped"],
                "n_pos_surv": entry["n_pos_surv"],
                "maps": rows,
                "complement_invariance_viols": compl_v,
                "delsarte_dual_viols": dual_v,
                "primal_viols": prim_v,
                "bound_viols": bnd_v,
                "exact_viols": compl_v + dual_v + prim_v + bnd_v,
            }

        slices = tuple(map(_audit, enumerate(self.slice_cache)))
        late_unw = tuple(filter(lambda s: bool(s["unwrapped"]) and int(s["horizon_l"]) >= 14, slices))  # type: ignore[arg-type]
        always_sep = _strict_sep_across(late_unw, _P2_METRICS) if HAS_NUMPY_SCIPY else ()
        return {
            "has_scipy": HAS_NUMPY_SCIPY,
            "n_slices": len(slices),
            "n_late_unwrapped": len(late_unw),
            "slices": slices,
            "always_separated_metrics": always_sep,
            "complement_invariance_viols": sum(map(lambda s: int(s["complement_invariance_viols"]), slices)),  # type: ignore[arg-type]
            "delsarte_dual_viols": sum(map(lambda s: int(s["delsarte_dual_viols"]), slices)),  # type: ignore[arg-type]
            "primal_viols": sum(map(lambda s: int(s["primal_viols"]), slices)),  # type: ignore[arg-type]
            "bound_viols": sum(map(lambda s: int(s["bound_viols"]), slices)),  # type: ignore[arg-type]
            "exact_viols": sum(map(lambda s: int(s["exact_viols"]), slices)),  # type: ignore[arg-type]
            "survived": len(always_sep) > 0,
        }


class ReedMullerCosetEngine:
    """Pillar 3: full-cube and apex-coset stripped `RM(1)`/`RM(2)` syndromes & `GA(n, 2)` derivatives."""

    def __init__(self, slice_cache: Tuple[Dict[str, object], ...]) -> None:
        self.slice_cache = slice_cache

    def run(
        self,
        precomputed: Optional[Sequence[Tuple[Dict[str, Dict[str, object]], Tuple[Dict[str, object], ...], Dict[str, Dict[str, object]], Tuple[Dict[str, object], ...]]]] = None,
    ) -> Dict[str, object]:
        k_cache = dict(map(lambda b: (b - 1, krawtchouk_matrix_int(b - 1)), _B_SCHEDULE))

        def _eval_full_and_apex(qs: Tuple[int, ...], n_bits: int, hm: Dict[str, object], sp: Dict[str, object]) -> Dict[str, object]:
            full = rm1_rm2_coset_syndrome_spectrum(qs, n_bits, exhaustive_deriv_max_n=7, hm_info=hm)
            out: Dict[str, object] = dict(full)
            if bool(sp.get("supported", False)) and n_bits >= 6:
                dom_idx = int(sp["dom_coset_idx"])  # type: ignore[arg-type]
                apex_qs: Tuple[int, ...] = sp["coset_upper_qs"][dom_idx]  # type: ignore[index]
                if len(apex_qs) >= 2:
                    ap_rm = rm1_rm2_coset_syndrome_spectrum(apex_qs, n_bits - 3, exhaustive_deriv_max_n=7)
                    out.update(map(lambda k: (f"apex_{k}", ap_rm.get(k)), _P3_INV_METRICS))
                    out["apex_code_size"] = len(apex_qs)
            return out

        def _audit(idx_e: Tuple[int, Dict[str, object]]) -> Dict[str, object]:
            idx, entry = idx_e
            n_bits = int(entry["n_bits"])  # type: ignore[arg-type]
            qs_map: Dict[str, Tuple[int, ...]] = entry["qs_by_map"]  # type: ignore[assignment]
            rnd_qs: Tuple[Tuple[int, ...], ...] = entry["rnd_qs"]  # type: ignore[assignment]
            hm_map, hm_rnd, sp_map, sp_rnd = precomputed[idx] if precomputed is not None else _compute_hm_and_split(entry, k_cache)
            rows = dict(map(lambda kv: (kv[0], _eval_full_and_apex(kv[1], n_bits, hm_map[kv[0]], sp_map[kv[0]])), qs_map.items()))
            rnd_evals = tuple(map(lambda qhs: _eval_full_and_apex(qhs[0], n_bits, qhs[1], qhs[2]), zip(rnd_qs, hm_rnd, sp_rnd)))
            apex_inv_keys = tuple(map(lambda k: f"apex_{k}", _P3_INV_METRICS))
            rnd_avg = _avg_metric_dicts(rnd_evals, _P3_INV_METRICS + _P3_NONINV_METRICS)
            if all(map(lambda r: r.get("apex_rm1_walsh_l4_norm") is not None, rnd_evals)):
                rnd_avg.update(_avg_metric_dicts(rnd_evals, apex_inv_keys))
            rows["mod16_rand"] = rnd_avg
            # Check exact ~q invariance of GA(n, 2)-invariant metrics (both 3x+1 and 3x-1_exc).
            compl_v = sum(
                map(
                    lambda k: int(abs(float(rows["3x+1"].get(k, 0.0)) - float(rows["3x+1_comp"].get(k, 0.0))) > 1e-5)  # type: ignore[arg-type]
                    + int(abs(float(rows["3x-1_exc"].get(k, 0.0)) - float(rows["3x-1_exc_comp"].get(k, 0.0))) > 1e-5),  # type: ignore[arg-type]
                    _P3_INV_METRICS,
                )
            )
            noninv_delta = round(
                max(map(lambda k: abs(float(rows["3x+1"].get(k, 0.0)) - float(rows["3x+1_comp"].get(k, 0.0))), _P3_NONINV_METRICS), default=0.0),  # type: ignore[arg-type]
                6,
            )
            return {
                "bits_b": entry["bits_b"],
                "n_bits": n_bits,
                "horizon_l": entry["horizon_l"],
                "unwrapped": entry["unwrapped"],
                "n_pos_surv": entry["n_pos_surv"],
                "maps": rows,
                "complement_invariance_viols": compl_v,
                "max_noninv_syndrome_compl_delta": noninv_delta,
                "exact_viols": compl_v,
            }

        slices = tuple(map(_audit, enumerate(self.slice_cache)))
        late_unw = tuple(filter(lambda s: bool(s["unwrapped"]) and int(s["horizon_l"]) >= 14, slices))  # type: ignore[arg-type]
        apex_inv_keys = tuple(map(lambda k: f"apex_{k}", _P3_INV_METRICS))
        always_sep = _strict_sep_across(late_unw, _P3_INV_METRICS + apex_inv_keys)
        return {
            "n_slices": len(slices),
            "n_late_unwrapped": len(late_unw),
            "slices": slices,
            "always_separated_metrics": always_sep,
            "complement_invariance_viols": sum(map(lambda s: int(s["complement_invariance_viols"]), slices)),  # type: ignore[arg-type]
            "max_noninv_syndrome_compl_delta": max(map(lambda s: float(s["max_noninv_syndrome_compl_delta"]), slices), default=0.0),  # type: ignore[arg-type]
            "exact_viols": sum(map(lambda s: int(s["exact_viols"]), slices)),  # type: ignore[arg-type]
            "survived": len(always_sep) > 0,
        }


@dataclass(frozen=True)
class CodingDelsarteSymbolicResult:
    """Exact verification summary for `K1`--`K4`, Krawtchouk involution, and `RM(r, n)` identities."""

    horizon_b: int
    has_sympy: bool
    krawtchouk_involution_viols: int
    macwilliams_viols: int
    k1_wrapped_compl_viols: int
    k1_unwrapped_broken: bool
    k3_q3_isometry_viols: int
    k4_wrapped_dual_zero_viols: int
    rm_orthogonality_viols: int
    rm2_4_carlet_viols: int
    foil2_broken: bool
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return dict(self.__dict__)


def _rm_generator_rows(r_ord: int, n_bits: int) -> Tuple[Tuple[int, ...], ...]:
    size = 1 << n_bits
    monoms = tuple(chain.from_iterable(map(lambda d: tuple(combinations(range(n_bits), d)), range(r_ord + 1))))
    return tuple(map(lambda mm: tuple(map(lambda x: 1 if all(map(lambda b: ((x >> b) & 1) == 1, mm)) else 0, range(size))), monoms))


class CodingDelsarteSymbolicEngine(BaseSymbolicTriageEngine):
    """Surgical `HAS_SYMPY`-guarded verifier for `K1`--`K4`, Krawtchouk, MacWilliams, and `RM`."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> CodingDelsarteSymbolicResult:
        horizon_b = max(5, min(8, int(horizon_l)))

        def _check_kraw(n: int) -> int:
            km = krawtchouk_matrix_int(n)
            target = 1 << n
            pairs_ij = chain.from_iterable(map(lambda i: tuple(map(lambda j: (i, j), range(n + 1))), range(n + 1)))
            if HAS_SYMPY and _sp_Matrix is not None:
                sm = _sp_Matrix(list(map(list, km)))
                sq = sm * sm
                return int(any(map(lambda ij: int(sq[ij[0], ij[1]]) != (target if ij[0] == ij[1] else 0), pairs_ij)))
            return sum(
                map(lambda ij: int(sum(map(lambda r: km[ij[0]][r] * km[r][ij[1]], range(n + 1))) != (target if ij[0] == ij[1] else 0)), pairs_ij)
            )

        kraw_v = sum(map(_check_kraw, range(3, 9)))
        mw_v = sum(
            map(
                lambda b: int(hamming_distance_and_macwilliams(zs_to_codewords(strict_ballot_survivor_cone(3, 1, b, 10, excise_cycles=True)), b - 1)["exact_viols"]),  # type: ignore[arg-type]
                (5, 6, 7),
            )
        )

        def _k1_wrap(b: int) -> int:
            return sum(
                map(
                    lambda lh: int(
                        zs_to_codewords(strict_ballot_survivor_cone(3, -1, b, lh, excise_cycles=False))
                        != complement_code(zs_to_codewords(strict_ballot_survivor_cone(3, 1, b, lh, excise_cycles=False)), b - 1)
                    ),
                    range(1, b + 1),
                )
            )

        k1_wrap_v = sum(map(_k1_wrap, range(4, horizon_b + 1)))
        k1_break = (
            zs_to_codewords(strict_ballot_survivor_cone(3, -1, 6, 8, excise_cycles=False))
            != complement_code(zs_to_codewords(strict_ballot_survivor_cone(3, 1, 6, 8, excise_cycles=False)), 5)
        ) and (
            zs_to_codewords(strict_ballot_survivor_cone(3, -1, 8, 10, excise_cycles=False))
            != complement_code(zs_to_codewords(strict_ballot_survivor_cone(3, 1, 8, 10, excise_cycles=False)), 7)
        )

        def _k3_map(spec: Tuple[str, int, int, bool]) -> int:
            zs = strict_ballot_survivor_cone(spec[1], spec[2], 8, 6, excise_cycles=spec[3])
            obs = tuple(sorted(frozenset(map(lambda q: q & 7, zs_to_codewords(zs)))))
            dists = tuple(sorted(map(lambda p: popcount_int(p[0] ^ p[1]), combinations(obs, 2))))
            return int(dists != (1, 1, 2))

        k3_v = sum(map(_k3_map, MAP_SPECS_9))
        q3_pos = frozenset(map(lambda q: q & 7, zs_to_codewords(strict_ballot_survivor_cone(3, 1, 8, 6, excise_cycles=True))))
        q3_f2 = frozenset(map(lambda q: q & 7, zs_to_codewords(strict_ballot_survivor_cone(5, 1, 8, 6, excise_cycles=False))))
        foil2_brk = (q3_pos != q3_f2) or (
            len(strict_ballot_survivor_cone(5, 1, 8, 12, excise_cycles=False))
            != len(strict_ballot_survivor_cone(3, 1, 8, 12, excise_cycles=True))
        )

        def _k4_case(bl: Tuple[int, int]) -> int:
            b, lh = bl
            hm = hamming_distance_and_macwilliams(zs_to_codewords(strict_ballot_survivor_cone(3, 1, b, lh, excise_cycles=False)), b - 1)
            q_cnt: Tuple[int, ...] = hm["q_counts"]  # type: ignore[assignment]
            return sum(map(lambda k: int(q_cnt[k] != 0), range(lh, b)))

        k4_v = sum(map(_k4_case, ((6, 3), (6, 4), (7, 4), (7, 5), (8, 4), (8, 6))))

        def _rm_orth(rn: Tuple[int, int]) -> int:
            r_ord, nb = rn
            rows = _rm_generator_rows(r_ord, nb)
            lim = nb - r_ord - 1
            return sum(map(lambda g: sum(map(lambda s: int(popcount_int(s) <= lim and f2_superset_syndrome(g, nb)[s] != 0), range(1 << nb))), rows))

        rm_orth_v = sum(map(_rm_orth, ((1, 4), (1, 5), (2, 4), (2, 5))))
        rm24_rows = _rm_generator_rows(2, 4)
        rm24_masks = tuple(map(lambda row: reduce(lambda a, ib: a | (1 << ib[0]) if ib[1] else a, enumerate(row), 0), rm24_rows))
        rm24_cw = tuple(map(lambda idx: reduce(lambda a, j: (a ^ rm24_masks[j]) if ((idx >> j) & 1) else a, range(len(rm24_masks)), 0), range(1 << len(rm24_masks))))

        def _check_carlet(qs: Tuple[int, ...]) -> int:
            rm_res = rm1_rm2_coset_syndrome_spectrum(qs, 4, exhaustive_deriv_max_n=5)
            f_mask = reduce(lambda a, q: a | (1 << q), qs, 0)
            exact_d = min(map(lambda cw: popcount_int(f_mask ^ cw), rm24_cw))
            return int(float(rm_res["rm2_carlet_nl2_lb"]) > float(exact_d) + 1e-9)  # type: ignore[arg-type]

        rm24_v = sum(
            map(
                _check_carlet,
                (
                    zs_to_codewords(strict_ballot_survivor_cone(3, 1, 5, 6, excise_cycles=True)),
                    zs_to_codewords(strict_ballot_survivor_cone(3, -1, 5, 6, excise_cycles=True)),
                    (0, 1, 2, 4, 8, 15),
                ),
            )
        )
        total_v = kraw_v + mw_v + k1_wrap_v + k3_v + k4_v + rm_orth_v + rm24_v + int(not k1_break)
        return CodingDelsarteSymbolicResult(
            horizon_b=horizon_b,
            has_sympy=HAS_SYMPY,
            krawtchouk_involution_viols=kraw_v,
            macwilliams_viols=mw_v,
            k1_wrapped_compl_viols=k1_wrap_v,
            k1_unwrapped_broken=bool(k1_break),
            k3_q3_isometry_viols=k3_v,
            k4_wrapped_dual_zero_viols=k4_v,
            rm_orthogonality_viols=rm_orth_v,
            rm2_4_carlet_viols=rm24_v,
            foil2_broken=bool(foil2_brk),
            exact_viols=total_v,
        )


class CodingDelsarteAnalyzer(BaseRoundTriageAnalyzer):
    """Unified 3-pillar analyser for Hamming/MacWilliams, exact Delsarte LP, and Reed-Muller cosets."""

    @property
    def domain_name(self) -> str:
        return "coding_delsarte_analysis"

    def _default_config(self) -> CodingDelsarteConfig:
        return CodingDelsarteConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg: CodingDelsarteConfig = config  # type: ignore[assignment]
        mode = str(cfg.mode)
        sym = CodingDelsarteSymbolicEngine.analyse(8).to_dict()
        cache = _build_slice_cache(cfg.max_b, cfg.min_pos_surv, cfg.seed) if mode != "symbolic" else ()
        k_cache = dict(map(lambda b: (b - 1, krawtchouk_matrix_int(b - 1)), _B_SCHEDULE))
        pre = tuple(map(lambda e: _compute_hm_and_split(e, k_cache), cache)) if mode != "symbolic" else ()
        p1 = HammingMacWilliamsEngine(cache).run(pre) if mode in ("hamming-mw", "all") else None
        p2 = DelsarteLPBoundsEngine(cache).run(pre) if mode in ("delsarte-lp", "all") else None
        p3 = ReedMullerCosetEngine(cache).run(pre) if mode in ("reed-muller", "all") else None
        parts = tuple(filter(lambda p: p is not None, (p1, p2, p3)))
        surv = sum(map(lambda p: 1 if bool(p["survived"]) else 0, parts))  # type: ignore[index]
        dual_v = int(p2["delsarte_dual_viols"]) if isinstance(p2, dict) else 0
        compl_v = sum(map(lambda p: int(p.get("complement_invariance_viols", 0)), parts))  # type: ignore[arg-type]
        exact_v = int(sym["exact_viols"]) + sum(map(lambda p: int(p["exact_viols"]), parts))  # type: ignore[index]
        return {
            "mode": mode,
            "has_sympy": HAS_SYMPY,
            "has_scipy": HAS_NUMPY_SCIPY,
            "verdict": "SURVIVED_CANDIDATE" if surv > 0 else "KILLED_FULL_FOIL_MATRIX",
            "n_pillars_survived": surv,
            "total_pillars": len(parts),
            "n_slices": len(cache),
            "exact_viols": exact_v,
            "delsarte_dual_viols": dual_v,
            "complement_invariance_viols": compl_v,
            "foil2_separated": bool(sym["foil2_broken"]),
            "collatz_conjecture_closed": False,
            "symbolic": sym,
            "hamming_mw_pillar": p1,
            "delsarte_lp_pillar": p2,
            "reed_muller_pillar": p3,
        }


# APAF Bioinformatics | coding_delsarte_analysis.py | Approved | 2026-12-22
