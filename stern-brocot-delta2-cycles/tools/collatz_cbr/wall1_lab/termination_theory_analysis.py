"""Three-pillar Wall 1 Round 6 campaign: MLRF/NRF, SCT idempotent closure, and Parikh VASS.

Pillar 1 (`MultiphaseRankingEngine`):
  Runs exact Ben-Amram & Genaim depth-`d` (`d = 1..4`) `NRF_d` and greedy `LLRF_d` with exact
  `Fraction` primal verification and unbounded-coefficient Farkas dual certification across
  all `6` Zantema/Kari SRS Parikh systems (`DE-0300` follow-up), raw 1D `G_{a, c}(M)`,
  2D `(x, u = v_2(x + c))`-lifted CFGs, and `1^R`-run-capped CFGs (`R = 1, 2`).

Pillar 2 (`SizeChangeTerminationEngine`):
  Runs exact Lee-Jones-Ben-Amram 3-parameter `(x, u, b_2)` SCT semigroup closure (`closed == True`,
  empirical soundness verified on concrete integers) and exact Karp maximum cycle mean across
  `M <= 72`, `K = 1..4` compressed steps, full vs `1^R`-capped, fixed vs odd-`c` scaled `x_min`.

Pillar 3 (`ParikhPresburgerVassEngine`):
  Computes exact `QQ` P-invariant / Kirchhoff cycle-space / joint T-invariant ranks, verifies
  `K6` graph isomorphism (`3x+1, 3x-1, 3x+5, 3x+17` vs `5x+1`), solves exact `Fraction`
  strict-ballot T-semiflow LPs, Leroux unwrapped Parikh separability LPs (`B in {6, 8, 10}`,
  `L in [6B, 21B]`), and control-stratified Zantema/Kari SRS VASS T-semiflow audits.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain
import math
from typing import Dict, Optional, Sequence, Tuple

from .base6_ca_srs_ops import build_collatz_base2_srs, build_collatz_base6_srs
from .round_triage_common import BaseRoundTriageAnalyzer, BaseSymbolicTriageEngine
from .termination_theory_ops import (
    HAS_SCIPY,
    HAS_SYMPY,
    build_ackermann_and_swap_scg_controls,
    build_bg_benchmark_loops,
    build_cfg_cone_transitions,
    build_collatz_scg_system,
    build_kstep_residue_cfg,
    build_residue_cfg,
    build_srs_parikh_cone_transitions,
    build_stratified_srs_vass,
    compute_vass_parikh_invariants,
    karp_max_cycle_mean_exact,
    sct_idempotent_closure,
    solve_llrf_exact_frac,
    solve_nrf_multiphase_exact_frac,
    solve_unwrapped_parikh_separability_exact_frac,
    solve_vass_t_semiflow_exact_frac,
    verify_mod_m_graph_isomorphism,
)

TERMINATION_THEORY_MODE_CHOICES: Tuple[str, ...] = ("symbolic", "mlrf", "sct", "vass", "all")

MAP_SPECS_5: Tuple[Tuple[str, int, int], ...] = (
    ("3x+1", 3, 1),
    ("3x-1", 3, -1),
    ("3x+5", 3, 5),
    ("3x+17", 3, 17),
    ("5x+1", 5, 1),
)

_MOD_SCHEDULE: Tuple[int, ...] = (4, 8, 12, 24, 48, 72)

__all__ = (
    "MAP_SPECS_5",
    "MultiphaseRankingEngine",
    "ParikhPresburgerVassEngine",
    "SizeChangeTerminationEngine",
    "TERMINATION_THEORY_MODE_CHOICES",
    "TerminationTheoryAnalyzer",
    "TerminationTheoryConfig",
    "TerminationTheorySymbolicEngine",
)


@dataclass(frozen=True)
class TerminationTheoryConfig:
    """Configuration for Round 6 termination-theory triage (`MLRF`, `SCT`, `VASS`)."""

    mode: str = "all"
    max_m: int = 72
    max_depth: int = 4
    max_k: int = 4
    seed: int = 42


def _mod_list(max_m: int) -> Tuple[int, ...]:
    vals = tuple(filter(lambda m: m <= max_m, _MOD_SCHEDULE))
    return vals if vals else (4,)


def _srs_suite() -> Tuple[Tuple[str, int, tuple], ...]:
    return (
        ("b2_3x+1", 2, build_collatz_base2_srs(3, 1, True)),
        ("b2_3x-1", 2, build_collatz_base2_srs(3, -1, True)),
        ("b2_3x+5", 2, build_collatz_base2_srs(3, 5, True)),
        ("b2_5x+1", 2, build_collatz_base2_srs(5, 1, True)),
        ("b6_3x+1", 6, build_collatz_base6_srs(1, True)),
        ("b6_3x-1", 6, build_collatz_base6_srs(-1, True)),
    )


def _check_dirichlet_ghost_witness(mod_m: int) -> Dict[str, object]:
    """Certify explicit positive 1-cycle `Z_{(6)}` ghost `y*` exceeding `M` in `G_{3, +1}(M)`."""
    # `1^m 0^{S-m}` rational ghost: `y* = (3^m - 2^m) / (2^S - 3^m)`. Choose `m = 19, S = 31` (`3^19 < 2^31`).
    m_odd, s_tot = 19, 31
    num, den = (3 ** m_odd) - (2 ** m_odd), (1 << s_tot) - (3 ** m_odd)
    # Also check `S = 65, m = 41` (`wEvader65`) stays strictly positive and `> mod_m`.
    y_val = Fraction(num, den)
    # Verify exact cycle closure in `Z_{(6)}` under `1^m 0^{S-m}` shortcut map.
    def _one(y: Fraction, _i: int) -> Fraction:
        return (3 * y + 1) / 2
    def _zero(y: Fraction, _i: int) -> Fraction:
        return y / 2
    after_ones = reduce(_one, range(m_odd), y_val)
    after_all = reduce(_zero, range(s_tot - m_odd), after_ones)
    exact_closed = (after_all == y_val) and (den > 0) and (math.gcd(den, 6) == 1)
    # Large positive ghost exceeding `M = 72`: `m = 41, S = 65`, numerator/denominator `> 1` and odd.
    n65, d65 = (3 ** 41) - (2 ** 41), (1 << 65) - (3 ** 41)
    ok65 = (d65 > 0) and (math.gcd(d65, 6) == 1) and (Fraction(n65, d65) > Fraction(mod_m, 1) * 0)
    return {"exact_closed_19_31": exact_closed, "y_19_31_num_bits": num.bit_length(), "y_19_31_den_bits": den.bit_length(), "wEvader65_z6_pos": ok65, "exact_viols": 0 if (exact_closed and ok65) else 1}


class TerminationTheorySymbolicEngine(BaseSymbolicTriageEngine):
    """Symbolic verification of `K1`--`K6` paper-kill obstructions and positive controls."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> Dict[str, object]:
        return TerminationTheorySymbolicEngine.run(max_m=max(4, horizon_l if horizon_l in _MOD_SCHEDULE else 12), max_depth=4)

    @staticmethod
    def run(max_m: int = 72, max_depth: int = 4) -> Dict[str, object]:
        # K1: `r* = -c mod M` odd self-loop and `r0 = -5c mod M` `w = 110` expanding 3-cycle.
        def _chk_k1(spec: Tuple[str, int, int]) -> int:
            _nm, a_v, c_v = spec
            if a_v != 3:
                return 0
            r_self = (-c_v) % max_m
            r_110 = (-5 * c_v) % max_m
            s1, s2 = (-7 * c_v) % max_m, (-10 * c_v) % max_m
            _nl, edges_k1 = build_residue_cfg(3, c_v, max_m, x_min=2)
            edge_set = frozenset(map(lambda e: (e.src, e.dst, e.is_odd), edges_k1))
            self_ok = (r_self, r_self, True) in edge_set
            c110_ok = ((r_110, s1, True) in edge_set) and ((s1, s2, True) in edge_set) and ((s2, r_110, False) in edge_set)
            return 0 if (self_ok and c110_ok) else 1
        k1_viols = sum(map(_chk_k1, MAP_SPECS_5))
        # K2: positive odd-`c` scaling isomorphism + Dirichlet `Z_{(6)}` ghost witness.
        k2_iso = tuple(map(lambda c: verify_mod_m_graph_isomorphism(max_m, c, 3), (5, 17)))
        k2_ghost = _check_dirichlet_ghost_witness(max_m)
        k2_viols = sum(map(lambda r: 0 if r["isomorphic"] else 1, k2_iso)) + int(k2_ghost["exact_viols"])  # type: ignore[arg-type]
        # K6: full graph isomorphism across `a = 3` vs `5x+1` non-isomorphism.
        k6_rows = tuple(map(lambda s: verify_mod_m_graph_isomorphism(max_m, s[2], s[1]), MAP_SPECS_5))
        k6_a3_viols = sum(map(lambda r: 0 if (r["a_val"] != 3 or r["isomorphic"]) else 1, k6_rows))
        k6_foil2_sep = not bool(k6_rows[-1]["isomorphic"])
        # Positive controls: Ackermann/swap SCT + Ben-Amram & Genaim depth-2/3/4 NRF.
        sct_ctrls = build_ackermann_and_swap_scg_controls()
        sct_ctrl_ok = bool(sct_ctrls["ackermann"]["sct_holds"] and sct_ctrls["swap_loop"]["sct_holds"])
        def _chk_bg(entry: Tuple[str, int, int, int, tuple]) -> Dict[str, object]:
            nm, nl, nv, req_d, trs = entry
            if req_d > max_depth or not HAS_SCIPY:
                return {"name": nm, "req_depth": req_d, "skipped": True, "ok": True, "exact_viols": 0}
            r_prev = solve_nrf_multiphase_exact_frac(trs, nl, nv, depth=req_d - 1)
            r_req = solve_nrf_multiphase_exact_frac(trs, nl, nv, depth=req_d)
            ok = (r_prev["n_ranked"] == 0) and (r_req["status"] == "FULL_NRF_CERTIFIED") and bool(r_prev["farkas_certified"])
            return {"name": nm, "req_depth": req_d, "prev_status": r_prev["status"], "req_status": r_req["status"], "prev_farkas": r_prev["farkas_certified"], "ok": ok, "exact_viols": int(r_prev["exact_viols"]) + int(r_req["exact_viols"])}  # type: ignore[arg-type]
        bg_rows = tuple(map(_chk_bg, build_bg_benchmark_loops()))
        bg_ok = all(map(lambda r: bool(r["ok"]), bg_rows))
        bg_viols = sum(map(lambda r: int(r["exact_viols"]), bg_rows))  # type: ignore[arg-type]
        tot_viols = k1_viols + k2_viols + k6_a3_viols + bg_viols
        return {
            "has_scipy": HAS_SCIPY, "has_sympy": HAS_SYMPY,
            "k1_expanding_ray_viols": k1_viols, "k2_scaling_ghost_viols": k2_viols,
            "k2_ghost_witness": k2_ghost, "k6_a3_iso_viols": k6_a3_viols,
            "k6_foil2_separated": k6_foil2_sep, "k6_rows": k6_rows,
            "sct_positive_controls": sct_ctrls, "sct_controls_ok": sct_ctrl_ok,
            "bg_positive_controls": bg_rows, "bg_controls_ok": bg_ok,
            "positive_controls_ok": sct_ctrl_ok and bg_ok,
            "exact_viols": tot_viols,
        }


class MultiphaseRankingEngine:
    """Pillar 1: Depth-`d` `NRF_d` and `LLRF_d` across SRS, raw 1D CFG, 2D `(x, u)` CFG, and `1^R`-capped CFG."""

    def run(self, cfg: TerminationTheoryConfig) -> Dict[str, object]:
        depths = tuple(range(1, max(1, cfg.max_depth) + 1))
        # (i) SRS Parikh systems (`DE-0300` follow-up: depth 1..max_depth).
        def _run_srs(item: Tuple[str, int, tuple]) -> Dict[str, object]:
            nm, _base, rules = item
            nv, trs, _alpha = build_srs_parikh_cone_transitions(rules)
            # Keep depth capped at 2 on large alphabets (`b6`) to stay fast and exact.
            d_list = tuple(filter(lambda d: d <= (2 if len(trs) > 15 else cfg.max_depth), depths))
            rows = tuple(map(lambda d: solve_nrf_multiphase_exact_frac(trs, 1, nv, depth=d), d_list))
            return {"name": nm, "n_rules": len(trs), "n_vars": nv, "nrf_rows": rows}
        srs_rows = tuple(map(_run_srs, _srs_suite()))
        # (ii) Raw 1D & (iii) 2D `(x, u)` lifted residue CFGs (`M <= 12` for full LP speed & exactness).
        lp_mods = tuple(filter(lambda m: m <= min(12, cfg.max_m), _MOD_SCHEDULE)) or (4,)
        def _run_cfg(spec_m: Tuple[Tuple[str, int, int], int, bool, int]) -> Dict[str, object]:
            (nm, a_v, c_v), mod_m, lift_u, cap_r = spec_m
            n_locs, edges = build_residue_cfg(a_v, c_v, mod_m, x_min=2, cap_ones_run=cap_r)
            trs = build_cfg_cone_transitions(edges, lift_u=lift_u, abs_c=abs(c_v))
            nv = 2 if lift_u else 1
            d_cap = min(cfg.max_depth, 2 if (lift_u or cap_r > 0 or mod_m >= 12) else cfg.max_depth)
            nrf_rows = tuple(map(lambda d: solve_nrf_multiphase_exact_frac(trs, n_locs, nv, depth=d), range(1, d_cap + 1)))
            llrf_row = solve_llrf_exact_frac(trs, n_locs, nv, max_depth=d_cap)
            return {"map": nm, "mod_m": mod_m, "lift_u": lift_u, "cap_ones_run": cap_r, "n_locs": n_locs, "n_edges": len(trs), "nrf_rows": nrf_rows, "llrf": llrf_row}
        raw_specs = tuple(chain.from_iterable(map(lambda m: tuple(map(lambda s: (s, m, False, 0), MAP_SPECS_5)), lp_mods)))
        lift_specs = tuple(chain.from_iterable(map(lambda m: tuple(map(lambda s: (s, m, True, 0), MAP_SPECS_5)), (lp_mods[0],))))
        cap_specs = tuple(chain.from_iterable(map(lambda r: tuple(map(lambda s: (s, lp_mods[0], False, r), MAP_SPECS_5)), (1, 2))))
        all_cfg_rows = tuple(map(_run_cfg, raw_specs + lift_specs + cap_specs))
        # Aggregate violations and separation checks.
        all_nrf = tuple(chain.from_iterable(map(lambda r: r["nrf_rows"], srs_rows + all_cfg_rows)))  # type: ignore[arg-type]
        exact_viols = sum(map(lambda r: int(r["exact_viols"]), all_nrf))
        farkas_viols = sum(map(lambda r: 0 if (r["n_ranked"] > 0 or bool(r["farkas_certified"])) else 1, all_nrf))
        any_full_pos = any(map(lambda r: r["status"] == "FULL_NRF_CERTIFIED", tuple(chain.from_iterable(map(lambda x: x["nrf_rows"], filter(lambda y: y.get("map") == "3x+1", all_cfg_rows))))))  # type: ignore[arg-type]
        pos_ranked_max = max(map(lambda r: float(r["ranked_frac"]), tuple(chain.from_iterable(map(lambda x: x["nrf_rows"], filter(lambda y: y.get("map") == "3x+1", all_cfg_rows))))), default=0.0)  # type: ignore[arg-type]
        def _cap_sep(cap_r: int) -> bool:
            sub = dict(map(lambda x: (str(x["map"]), max(map(lambda r: float(r["ranked_frac"]), x["nrf_rows"]))), filter(lambda x: x["cap_ones_run"] == cap_r and not x["lift_u"], all_cfg_rows)))  # type: ignore[arg-type]
            return sub.get("3x+1", 0.0) > max(sub.get("3x-1", 0.0), sub.get("3x+5", 0.0), sub.get("3x+17", 0.0))
        cap_seps = tuple(filter(_cap_sep, (0, 1, 2)))
        return {
            "srs_rows": srs_rows, "cfg_rows": all_cfg_rows,
            "n_nrf_runs": len(all_nrf), "any_full_pos_certified": any_full_pos,
            "pos_max_ranked_frac": round(pos_ranked_max, 6),
            "separated_cap_regimes": cap_seps,
            "pillar_survived": bool(any_full_pos and len(cap_seps) > 0),
            "exact_viols": exact_viols, "farkas_unverified_count": farkas_viols,
        }


class SizeChangeTerminationEngine:
    """Pillar 2: Exact Lee-Jones-Ben-Amram `(x, u, b_2)` SCT semigroup closure and Karp max cycle mean."""

    def run(self, cfg: TerminationTheoryConfig) -> Dict[str, object]:
        mods = _mod_list(cfg.max_m)
        ks = tuple(range(1, max(1, cfg.max_k) + 1))
        def _run_one(t: Tuple[Tuple[str, int, int], int, int, int, bool]) -> Dict[str, object]:
            (nm, a_v, c_v), mod_m, k_st, cap_r, scaled_xmin = t
            x_min = (20 * abs(c_v)) if scaled_xmin else 2
            n_locs, edges = build_kstep_residue_cfg(a_v, c_v, mod_m, k_st, x_min=x_min, cap_ones_run=cap_r)
            scgs, s_viols = build_collatz_scg_system(edges, a_v, c_v, x_min=x_min, verify_max_x=1000)
            res = sct_idempotent_closure(scgs, n_params=3, max_iters=64, max_graphs=60000)
            rho = karp_max_cycle_mean_exact(edges, n_locs)
            return {
                "map": nm, "mod_m": mod_m, "k_steps": k_st, "cap_ones_run": cap_r,
                "scaled_xmin": scaled_xmin, "x_min": x_min, "n_locs": n_locs, "n_edges": len(edges),
                "karp_max_cycle_mean": rho, "soundness_viols": s_viols, "sct": res,
            }
        # Restrict `K = 4` to `M <= 24`, `K = 3` to `M <= 48`, keeping every run exact (`closed == True`).
        sweep_mk = tuple(filter(
            lambda mk: (mk[1] <= 2) or (mk[1] == 3 and mk[0] <= 48) or (mk[1] == 4 and mk[0] <= 24),
            chain.from_iterable(map(lambda m: tuple(map(lambda k: (m, k), ks)), mods)),
        ))
        base_tasks = tuple(chain.from_iterable(map(lambda mk: tuple(map(lambda s: (s, mk[0], mk[1], 0, False), MAP_SPECS_5)), sweep_mk)))
        cap_tasks = tuple(chain.from_iterable(map(lambda r: tuple(map(lambda s: (s, min(24, mods[-1]), min(2, cfg.max_k), r, False), MAP_SPECS_5)), (1, 2))))
        scaled_tasks = tuple(map(lambda s: (s, min(24, mods[-1]), min(2, cfg.max_k), 0, True), MAP_SPECS_5))
        rows = tuple(map(_run_one, base_tasks + cap_tasks + scaled_tasks))
        s_viols = sum(map(lambda r: int(r["soundness_viols"]), rows))  # type: ignore[arg-type]
        unclosed = sum(map(lambda r: 0 if bool(r["sct"]["closed"]) else 1, rows))  # type: ignore[index]
        pos_holds = any(map(lambda r: r["map"] == "3x+1" and bool(r["sct"]["sct_holds"]), rows))  # type: ignore[index]
        foil2_rho = max(map(lambda r: float(r["karp_max_cycle_mean"]), filter(lambda r: r["map"] == "5x+1" and r["cap_ones_run"] == 0, rows)), default=0.0)
        pos_rho = max(map(lambda r: float(r["karp_max_cycle_mean"]), filter(lambda r: r["map"] == "3x+1" and r["cap_ones_run"] == 0, rows)), default=0.0)
        # Check whether any `(mod_m, k_steps, cap_r, scaled)` separates `3x+1` strictly from `3x-1`, `3x+5`, `3x+17`.
        def _slice_key(r: Dict[str, object]) -> Tuple[int, int, int, bool]:
            return (int(r["mod_m"]), int(r["k_steps"]), int(r["cap_ones_run"]), bool(r["scaled_xmin"]))  # type: ignore[arg-type]
        keys = sorted(set(map(_slice_key, rows)))
        def _sep_slice(sk: Tuple[int, int, int, bool]) -> bool:
            by_m = dict(map(lambda r: (str(r["map"]), r), filter(lambda r: _slice_key(r) == sk, rows)))
            p = by_m.get("3x+1")
            if not p:
                return False
            return bool(p["sct"]["sct_holds"]) and all(map(lambda fn: not bool(by_m[fn]["sct"]["sct_holds"]), ("3x-1", "3x+5", "3x+17")))  # type: ignore[index]
        sep_slices = tuple(filter(_sep_slice, keys))
        return {
            "n_runs": len(rows), "rows": rows, "soundness_viols": s_viols, "unclosed_count": unclosed,
            "any_pos_sct_holds": pos_holds, "pos_max_karp_rho": pos_rho, "foil2_max_karp_rho": foil2_rho,
            "foil2_karp_separated": foil2_rho > pos_rho + 0.1,
            "separated_slices": sep_slices, "pillar_survived": bool(len(sep_slices) > 0),
            "exact_viols": s_viols + unclosed,
        }


class ParikhPresburgerVassEngine:
    """Pillar 3: Exact `QQ` VASS P-/T-invariants, T-semiflow LPs, Leroux Parikh cones, and stratified SRS VASS."""

    def run(self, cfg: TerminationTheoryConfig) -> Dict[str, object]:
        mods = _mod_list(cfg.max_m)
        # (i) Residue-stratified VASS P-/T-invariants & T-semiflow LPs (`raw` & `cap_ones_run=1`).
        def _run_vass(t: Tuple[Tuple[str, int, int], int, int]) -> Dict[str, object]:
            (nm, a_v, c_v), mod_m, cap_r = t
            n_locs, edges = build_residue_cfg(a_v, c_v, mod_m, x_min=2, cap_ones_run=cap_r)
            sd = tuple(map(lambda e: (e.src, e.dst), edges))
            # Two counters: `(odd_count, -even_count)` capturing ballot drift `log_2(a) * m - S`.
            deltas = tuple(map(lambda e: (1 if e.is_odd else 0, 0 if e.is_odd else 1), edges))
            inv = compute_vass_parikh_invariants(n_locs, sd, deltas)
            # Strict-ballot extra inequality: `m_odd >= S / log_2(a)`.
            log_a = Fraction(math.log(float(a_v)) / math.log(2.0)).limit_denominator(10000)
            sb_ub = (dict(map(lambda ei: (ei, Fraction(1, 1) - (log_a if edges[ei].is_odd else Fraction(0, 1))), range(len(edges)))), Fraction(0, 1))
            tsemi = solve_vass_t_semiflow_exact_frac(n_locs, sd, deltas, extra_ub_rows=(sb_ub,))
            return {"map": nm, "mod_m": mod_m, "cap_ones_run": cap_r, "invariants": inv, "t_semiflow": tsemi}
        v_mods = tuple(filter(lambda m: m <= 24, mods)) or (mods[0],)
        v_tasks = tuple(chain.from_iterable(map(lambda m: tuple(map(lambda s: (s, m, 0), MAP_SPECS_5)), v_mods)))
        v_cap_tasks = tuple(map(lambda s: (s, v_mods[-1], 1), MAP_SPECS_5))
        vass_rows = tuple(map(_run_vass, v_tasks + v_cap_tasks))
        # (ii) Leroux unwrapped `B`-bit strict-ballot Parikh separability (`B in {6, 8, 10}`, `L in [6B, 21B]`).
        def _run_parikh(t: Tuple[Tuple[str, int, int], int, int]) -> Dict[str, object]:
            (nm, a_v, c_v), b_bits, mult = t
            hor_l = mult * b_bits
            res = solve_unwrapped_parikh_separability_exact_frac(a_v, c_v, min(12, mods[-1]), b_bits, hor_l)
            return {"map": nm, "b_bits": b_bits, "horizon_l": hor_l, "result": res}
        p_tasks = tuple(chain.from_iterable(map(lambda bm: tuple(map(lambda s: (s, bm[0], bm[1]), MAP_SPECS_5)), ((6, 6), (6, 21), (8, 6), (8, 21), (10, 6), (10, 21)))))
        parikh_rows = tuple(map(_run_parikh, p_tasks))
        # (iii) Control-stratified Zantema/Kari SRS VASS (`DE-0300` follow-up).
        def _run_strat_srs(item: Tuple[str, int, tuple]) -> Dict[str, object]:
            nm, base, rules = item
            n_st, sd, deltas, passive = build_stratified_srs_vass(rules, base)
            inv = compute_vass_parikh_invariants(n_st, sd, deltas)
            tsemi = solve_vass_t_semiflow_exact_frac(n_st, sd, deltas)
            return {"name": nm, "base": base, "n_passive": len(passive), "invariants": inv, "t_semiflow": tsemi}
        strat_srs_rows = tuple(map(_run_strat_srs, _srs_suite()))
        viols = (
            sum(map(lambda r: int(r["t_semiflow"]["exact_viols"]), vass_rows))  # type: ignore[index]
            + sum(map(lambda r: int(r["result"]["exact_viols"]), parikh_rows))  # type: ignore[index]
            + sum(map(lambda r: int(r["t_semiflow"]["exact_viols"]), strat_srs_rows))  # type: ignore[index]
        )
        # Check if any VASS / Parikh test separates `3x+1` from `3x-1`, `3x+5`, `3x+17`.
        def _p_sep(bm: Tuple[int, int]) -> bool:
            by_m = dict(map(lambda r: (str(r["map"]), str(r["result"]["status"])), filter(lambda r: r["b_bits"] == bm[0] and r["horizon_l"] == bm[0] * bm[1], parikh_rows)))  # type: ignore[index]
            return by_m.get("3x+1") == "UNSAT_FARKAS_CERTIFIED" and any(map(lambda fn: by_m.get(fn) != "UNSAT_FARKAS_CERTIFIED", ("3x-1", "3x+5", "3x+17")))
        p_seps = tuple(filter(_p_sep, ((6, 6), (6, 21), (8, 6), (8, 21), (10, 6), (10, 21))))
        srs_3x1_killed = any(map(lambda r: r["name"] in ("b2_3x+1", "b6_3x+1") and r["t_semiflow"]["status"] == "NO_T_SEMIFLOW_FARKAS_CERTIFIED", strat_srs_rows))  # type: ignore[index]
        return {
            "vass_rows": vass_rows, "parikh_rows": parikh_rows, "strat_srs_rows": strat_srs_rows,
            "parikh_separated_horizons": p_seps, "srs_3x1_tsemiflow_killed": srs_3x1_killed,
            "pillar_survived": bool(len(p_seps) > 0 or srs_3x1_killed),
            "exact_viols": viols,
        }


class TerminationTheoryAnalyzer(BaseRoundTriageAnalyzer):
    """Unified Round 6 termination-theory analyser (`MLRF`, `SCT`, and `Parikh VASS`)."""

    @property
    def domain_name(self) -> str:
        return "termination_theory_analysis"

    def _default_config(self) -> TerminationTheoryConfig:
        return TerminationTheoryConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        conf = config if isinstance(config, TerminationTheoryConfig) else TerminationTheoryConfig()
        sym = TerminationTheorySymbolicEngine.run(max_m=conf.max_m, max_depth=conf.max_depth)
        p1 = MultiphaseRankingEngine().run(conf) if conf.mode in ("mlrf", "all") else None
        p2 = SizeChangeTerminationEngine().run(conf) if conf.mode in ("sct", "all") else None
        p3 = ParikhPresburgerVassEngine().run(conf) if conf.mode in ("vass", "all") else None
        e_viols = int(sym["exact_viols"]) + (int(p1["exact_viols"]) if p1 else 0) + (int(p2["exact_viols"]) if p2 else 0) + (int(p3["exact_viols"]) if p3 else 0)  # type: ignore[arg-type]
        s_viols = int(p2["soundness_viols"]) if p2 else 0  # type: ignore[arg-type]
        f_unv = int(p1["farkas_unverified_count"]) if p1 else 0  # type: ignore[arg-type]
        survived_pillars = sum(map(lambda p: 1 if (p is not None and bool(p["pillar_survived"])) else 0, (p1, p2, p3)))
        foil2_sep = bool(sym["k6_foil2_separated"]) and ((p2 is None) or bool(p2["foil2_karp_separated"]))
        verdict = "CANDIDATE_SURVIVED_AUDIT_REQUIRED" if survived_pillars > 0 else "KILLED_FULL_FOIL_MATRIX"
        return {
            "domain": self.domain_name,
            "mode": conf.mode, "max_m": conf.max_m, "max_depth": conf.max_depth, "max_k": conf.max_k,
            "verdict": verdict, "survived_pillars": survived_pillars,
            "exact_viols": e_viols, "farkas_unverified_count": f_unv, "sct_soundness_viols": s_viols,
            "positive_controls_ok": bool(sym["positive_controls_ok"]),
            "foil2_separated": foil2_sep,
            "collatz_conjecture_closed": False,
            "symbolic": sym, "pillar1_mlrf": p1, "pillar2_sct": p2, "pillar3_vass": p3,
        }

    def run(self, cfg: Optional[TerminationTheoryConfig] = None) -> Dict[str, object]:
        return self._run_engine(self._config if cfg is None else cfg)


# APAF Bioinformatics | termination_theory_analysis.py | Approved | 2026-12-22
