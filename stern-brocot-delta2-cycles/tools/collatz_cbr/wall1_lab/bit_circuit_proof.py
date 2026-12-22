"""Three-pillar Wall 1 campaign: unwrapped Boolean algebra/ROBDD, `{0,1}` full-adder polytope LP/MILP, and F_2 PC.

Pillar 1 (`SurvivorConeBooleanAlgebraEngine`):
  Evaluates the exact Boolean survival indicator `f_{B,L}^{(c)}` on the unwrapped `B`-bit odd
  cone `[1, 2^B)` across `L in (6, 10, 14, 18, 24)` (`|S| >= 8`): exact F_2 Mobius ANF degree
  & density, raw and MSB-only annihilator Hilbert dimensions, truncated-cone Walsh-Hadamard
  nonlinearity, and exact bottom-up LSB-first / MSB-first ROBDD node counts & peak widths,
  compared against `3x-1` (raw & excised), `3x+5`, `3x+13`, `3x+17`, `3x-23`, `3x+25`, `5x+1`,
  and mod-16-histogram-matched random odd subsets.

Pillar 2 (`BitAdderPolytopeProofEngine`):
  Builds the exact sparse `{0, 1}` ripple-carry full-adder convex-hull polytope (`6` carry-out
  facets, exact shift-switch McCormick facets, unwrapped truncation, and strict-ballot linear
  inequalities) on full cones `B = 3, 4` (`L = 6, 7`) and dyadic shells `B = 5..8` (`L_ext` and
  `L_ext - 1`). Certifies SA-1 LP feasibility (`PhantomFeasible` with explicit fractional
  bit-phantom profiles) or exact `Fraction` Farkas UNSAT duals, plus exact `{0, 1}` MILP
  witnesses (`5.0s` cap) with zero float trust.

Pillar 3 (`F2PolynomialCalculusEngine`):
  Constructs the exact degree <= 2 Boolean carry ideal over `F_2[x, k, cnt]/(v^2 - v)` with
  unary strict-ballot counter on `B = 3, 4` (`L = 6, 7`), runs fixed-point unit/XOR propagation,
  exact degree-2 and degree-3 Macaulay F_2 Polynomial Calculus Gaussian elimination, and surgical
  SymPy `GF(2)` Groebner checks. Also measures exact forward parity-bit ANF degree diffusion
  `deg_{F_2}(w_t^{(c)}(u))` across `B in (8, 10, 12)` (`t = 0..16`) for all `8` maps.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import chain
from typing import Dict, Optional, Sequence, Tuple

from .bit_circuit_proof_ops import (
    HAS_SCIPY,
    HAS_SYMPY,
    anf_degree_and_density,
    build_bit_adder_polytope,
    build_exact_robdd,
    build_f2_carry_polynomial_system,
    exact_shell_extinction_horizon,
    f2_annihilator_hilbert_ranks,
    f2_mobius_anf,
    forward_parity_anf_diffusion,
    run_f2_macaulay_pc,
    run_f2_unit_xor_propagation,
    run_sympy_gf2_groebner_check,
    sample_mod16_matched_random_cone,
    solve_bit_polytope_sa1_and_milp,
    strict_ballot_survivor_cone,
    truncated_walsh_nonlinearity,
    verify_full_adder_convex_hull_facets,
    verify_orbit_satisfies_bit_polytope,
    verify_orbit_satisfies_f2_system,
)
from .round_triage_common import BaseRoundTriageAnalyzer, mean_float

BIT_CIRCUIT_MODE_CHOICES: Tuple[str, ...] = ("anf-robdd", "sa-milp", "pc-f2", "all")

__all__ = (
    "BIT_CIRCUIT_MODE_CHOICES",
    "BitAdderPolytopeProofEngine",
    "BitCircuitProofAnalyzer",
    "BitCircuitProofConfig",
    "F2PolynomialCalculusEngine",
    "SurvivorConeBooleanAlgebraEngine",
)

_MAP_SPECS_8: Tuple[Tuple[str, int, int], ...] = (
    ("3x+1", 3, 1),
    ("3x-1", 3, -1),
    ("3x+5", 3, 5),
    ("3x+13", 3, 13),
    ("3x+17", 3, 17),
    ("3x-23", 3, -23),
    ("3x+25", 3, 25),
    ("5x+1", 5, 1),
)

_P2_FOIL_SPECS: Tuple[Tuple[str, int, int], ...] = (
    ("3x+1", 3, 1),
    ("3x-1", 3, -1),
    ("3x+5", 3, 5),
    ("5x+1", 5, 1),
    ("3x+17", 3, 17),
)

_P2_DYADIC_TARGETS: Tuple[Tuple[int, int], ...] = (
    (5, 59),
    (6, 54),
    (7, 51),
    (8, 40),
)


@dataclass(frozen=True)
class BitCircuitProofConfig:
    """Configuration for the 3-pillar bit-level Boolean/SA-1/MILP/PC campaign."""

    mode: str = "all"
    max_b: int = 14
    dyadic_max_b: int = 8
    seed: int = 42
    milp_time_limit: float = 5.0


def _zs_to_truth_table(zs: Sequence[int], bits_b: int) -> Tuple[int, ...]:
    size = 1 << (bits_b - 1)
    u_set = frozenset(map(lambda z: (z - 1) >> 1, zs))
    return tuple(map(lambda u: 1 if u in u_set else 0, range(size)))


class SurvivorConeBooleanAlgebraEngine:
    """Pillar 1: exact ANF, raw/MSB Hilbert annihilator, Walsh nonlinearity, and ROBDD widths."""

    def __init__(self, max_b: int = 14, seed: int = 42) -> None:
        self.max_b = max(8, min(16, int(max_b)))
        self.seed = int(seed)

    def _eval_one_set(
        self, zs: Tuple[int, ...], bits_b: int, strip_bits: int, check_robdd: bool
    ) -> Dict[str, object]:
        n_vars = bits_b - 1
        tt = _zs_to_truth_table(zs, bits_b)
        anf = f2_mobius_anf(tt, n_vars)
        anf_st = anf_degree_and_density(anf, n_vars)
        pts_u = tuple(map(lambda z: (z - 1) >> 1, zs))
        hilb_raw = f2_annihilator_hilbert_ranks(pts_u, n_vars, max_deg=2, strip_low_bits=0)
        hilb_msb = f2_annihilator_hilbert_ranks(pts_u, n_vars, max_deg=2, strip_low_bits=strip_bits)
        walsh = truncated_walsh_nonlinearity(tt, n_vars)
        nw = max(1, len(zs))
        out: Dict[str, object] = {
            "n_surv": len(zs),
            "anf_deg": anf_st["anf_deg"],
            "anf_density": anf_st["anf_density"],
            "raw_ann_d2_ratio": hilb_raw["by_deg"].get("d2", {}).get("ann_ratio", 0.0),  # type: ignore[union-attr]
            "msb_ann_d2_ratio": hilb_msb["by_deg"].get("d2", {}).get("ann_ratio", 0.0),  # type: ignore[union-attr]
            "walsh_nl_ratio": walsh["walsh_nl_ratio"],
            "exact_viols": 0,
        }
        if check_robdd:
            r_lsb = build_exact_robdd(tt, n_vars, order="lsb")
            r_msb = build_exact_robdd(tt, n_vars, order="msb")
            out.update({
                "robdd_lsb_nodes": r_lsb["n_nodes_nonterm"],
                "robdd_lsb_peak": r_lsb["peak_width"],
                "robdd_lsb_per_surv": round(float(r_lsb["n_nodes_nonterm"]) / float(nw), 4),  # type: ignore[arg-type]
                "robdd_msb_nodes": r_msb["n_nodes_nonterm"],
                "robdd_msb_peak": r_msb["peak_width"],
                "robdd_msb_per_surv": round(float(r_msb["n_nodes_nonterm"]) / float(nw), 4),  # type: ignore[arg-type]
                "exact_viols": int(r_lsb["exact_viols"]) + int(r_msb["exact_viols"]),  # type: ignore[arg-type]
            })
        return out

    def _audit_slice(self, bits_b: int, horizon_l: int) -> Optional[Dict[str, object]]:
        pos_zs = strict_ballot_survivor_cone(3, 1, bits_b, horizon_l, excise_cycles=True)
        if len(pos_zs) < 8:
            return None
        strip_bits = 4 if bits_b >= 10 else 2
        # Verify Mobius ANF involution exactness once per slice on pos_zs.
        n_vars = bits_b - 1
        tt_pos = _zs_to_truth_table(pos_zs, bits_b)
        anf_twice = f2_mobius_anf(f2_mobius_anf(tt_pos, n_vars), n_vars)
        mobius_viols = int(anf_twice != tt_pos)

        def _row(spec: Tuple[str, int, int, bool]) -> Tuple[str, Dict[str, object]]:
            lbl, av, cv, exc = spec
            zs = pos_zs if lbl == "3x+1" else strict_ballot_survivor_cone(av, cv, bits_b, horizon_l, excise_cycles=exc)
            return (lbl, self._eval_one_set(zs, bits_b, strip_bits, check_robdd=True))

        specs: Tuple[Tuple[str, int, int, bool], ...] = (
            ("3x+1", 3, 1, True),
            ("3x-1_raw", 3, -1, False),
            ("3x-1_exc", 3, -1, True),
            ("3x+5", 3, 5, True),
            ("3x+13", 3, 13, True),
            ("3x+17", 3, 17, True),
            ("3x-23", 3, -23, True),
            ("3x+25", 3, 25, True),
            ("5x+1", 5, 1, False),
        )
        rows = dict(map(_row, specs))
        # Mod-16-matched random odd controls (3 seeds averaged).
        rnd_evals = tuple(
            map(
                lambda sd: self._eval_one_set(
                    sample_mod16_matched_random_cone(pos_zs, bits_b, self.seed + bits_b * 100 + horizon_l * 10 + sd),
                    bits_b,
                    strip_bits,
                    check_robdd=True,
                ),
                (0, 1, 2),
            )
        )
        metric_keys = (
            "anf_deg",
            "anf_density",
            "raw_ann_d2_ratio",
            "msb_ann_d2_ratio",
            "walsh_nl_ratio",
            "robdd_lsb_per_surv",
            "robdd_msb_per_surv",
        )
        rnd_avg: Dict[str, object] = {"n_surv": len(pos_zs), "exact_viols": 0}
        rnd_avg.update(
            map(
                lambda k: (k, round(mean_float(tuple(map(lambda r: float(r[k]), rnd_evals))), 6)),  # type: ignore[arg-type]
                metric_keys,
            )
        )
        rows["mod16_rand"] = rnd_avg
        exact_viols = (
            mobius_viols
            + sum(map(lambda r: int(r["exact_viols"]), rows.values()))  # type: ignore[arg-type]
            + sum(map(lambda r: int(r["exact_viols"]), rnd_evals))  # type: ignore[arg-type]
        )
        return {
            "bits_b": bits_b,
            "horizon_l": horizon_l,
            "strip_bits": strip_bits,
            "n_pos_surv": len(pos_zs),
            "maps": rows,
            "exact_viols": exact_viols,
        }

    def run(self) -> Dict[str, object]:
        b_list = tuple(filter(lambda b: b <= self.max_b, (8, 10, 12, 14)))
        l_list = (6, 10, 14, 18, 24)
        bl_pairs = tuple(chain.from_iterable(map(lambda b: tuple(map(lambda lh: (b, lh), l_list)), b_list)))
        slices = tuple(filter(lambda x: x is not None, map(lambda bl: self._audit_slice(bl[0], bl[1]), bl_pairs)))
        exact_viols = sum(map(lambda s: int(s["exact_viols"]), slices))  # type: ignore[index]
        # Require strict separation across ALL late slices (L >= 14) from ALL foils AND mod16_rand.
        late = tuple(filter(lambda s: int(s["horizon_l"]) >= 14, slices))  # type: ignore[index]
        foil_keys = ("3x-1_raw", "3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23", "3x+25", "5x+1", "mod16_rand")
        check_metrics = ("anf_deg", "msb_ann_d2_ratio", "walsh_nl_ratio", "robdd_lsb_per_surv", "robdd_msb_per_surv")

        def _sep(sl: Dict[str, object], mk: str) -> bool:
            mp = sl["maps"]  # type: ignore[assignment]
            pv = float(mp["3x+1"][mk])  # type: ignore[index]
            fvs = tuple(map(lambda k: float(mp[k][mk]), foil_keys))  # type: ignore[index]
            return pv < min(fvs) - 1e-6 or pv > max(fvs) + 1e-6

        always_sep = tuple(
            filter(lambda mk: bool(late) and all(map(lambda s: _sep(s, mk), late)), check_metrics)  # type: ignore[arg-type]
        )
        return {
            "n_slices": len(slices),
            "n_late_slices": len(late),
            "slices": slices,
            "always_separated_metrics": always_sep,
            "exact_viols": exact_viols,
            "survived": len(always_sep) > 0,
        }


class BitAdderPolytopeProofEngine:
    """Pillar 2: `{0, 1}` full-adder polytope LP (SA-1), exact `Fraction` Farkas duals, and MILP."""

    def __init__(self, milp_time_limit: float = 5.0, dyadic_max_b: int = 8) -> None:
        self.milp_time_limit = float(milp_time_limit)
        self.dyadic_max_b = int(dyadic_max_b)

    def _run_case(
        self, label: str, a_val: int, c_val: int, bits_b: int, horizon_l: int, dyadic_shell: bool
    ) -> Dict[str, object]:
        poly = build_bit_adder_polytope(a_val, c_val, bits_b, horizon_l, dyadic_shell=dyadic_shell)
        # Verify genuine integer survivors (when present) satisfy EVERY LP constraint with 0 viols.
        exact_surv = strict_ballot_survivor_cone(a_val, c_val, bits_b, horizon_l, excise_cycles=False, dyadic_shell=dyadic_shell)
        orbit_viols = (
            verify_orbit_satisfies_bit_polytope(poly, a_val, c_val, exact_surv[0]) if exact_surv else 0
        )
        solved = solve_bit_polytope_sa1_and_milp(
            poly, a_val, c_val, bits_b, horizon_l, milp_time_limit=self.milp_time_limit
        )
        # Check champ_fp == 0 when exact integer survivors exist and MILP finished.
        champ_fp = int(bool(exact_surv) and solved.get("milp_status") == "UNSAT")
        return {
            "map": label,
            "bits_b": bits_b,
            "horizon_l": horizon_l,
            "dyadic_shell": dyadic_shell,
            "exact_has_surv": bool(exact_surv),
            "exact_n_surv": len(exact_surv),
            "exact_first_surv": exact_surv[0] if exact_surv else None,
            "orbit_poly_viols": orbit_viols,
            "champ_fp": champ_fp,
            **solved,
        }

    def run(self) -> Dict[str, object]:
        fa_viols = verify_full_adder_convex_hull_facets()
        full_tasks = tuple(
            chain.from_iterable(
                map(
                    lambda spec: tuple(
                        map(lambda bl: (spec[0], spec[1], spec[2], bl[0], bl[1], False), ((3, 6), (3, 7), (4, 6), (4, 7)))
                    ),
                    _P2_FOIL_SPECS,
                )
            )
        )
        full_rows = tuple(map(lambda t: self._run_case(*t), full_tasks))

        # Dyadic shells B = 5..dyadic_max_b at L_ext - 1 (SAT) and L_ext (3x+1 UNSAT) for 3x+1 and 3x-1
        # (5x+1 grows 1.32 bits/step, hitting >25k rows at L=59, so test 5x+1 on full cones B=3,4 & L=16).
        d_targets = tuple(filter(lambda bl: bl[0] <= self.dyadic_max_b, _P2_DYADIC_TARGETS))
        dyadic_tasks = tuple(
            chain.from_iterable(
                map(
                    lambda spec: tuple(
                        chain.from_iterable(
                            map(
                                lambda bl: (
                                    (spec[0], spec[1], spec[2], bl[0], bl[1] - 1, True),
                                    (spec[0], spec[1], spec[2], bl[0], bl[1], True),
                                ),
                                d_targets,
                            )
                        )
                    ),
                    (("3x+1", 3, 1), ("3x-1", 3, -1)),
                )
            )
        ) + (tuple(map(lambda b: ("5x+1", 5, 1, b, 16, True), filter(lambda b: b <= self.dyadic_max_b, (5, 6)))))
        dyadic_rows = tuple(map(lambda t: self._run_case(*t), dyadic_tasks))

        all_rows = full_rows + dyadic_rows
        exact_viols = (
            fa_viols
            + sum(map(lambda r: int(r["orbit_poly_viols"]) + int(r["exact_viols"]) + int(r["champ_fp"]), all_rows))
        )
        # Pillar 2 survives ONLY if SA-1 LP produces a valid exact Fraction Farkas UNSAT dual on 3x+1.
        pos_unsat_rows = tuple(filter(lambda r: r["map"] == "3x+1" and not bool(r["exact_has_surv"]), all_rows))
        farkas_hits = tuple(filter(lambda r: bool(r.get("exact_farkas_valid", False)), pos_unsat_rows))
        # Also verify exact extinction horizons on B = 3..9 dyadic shells.
        shell_ext = tuple(
            map(lambda b: exact_shell_extinction_horizon(3, 1, b, max_l=120, dyadic_shell=True), range(3, 10))
        )
        return {
            "has_scipy": HAS_SCIPY,
            "fa_facet_viols": fa_viols,
            "shell_extinctions": shell_ext,
            "full_cone_rows": full_rows,
            "dyadic_shell_rows": dyadic_rows,
            "n_pos_unsat_cases": len(pos_unsat_rows),
            "n_sa1_exact_farkas_unsat": len(farkas_hits),
            "exact_viols": exact_viols,
            "survived": len(farkas_hits) > 0,
        }


class F2PolynomialCalculusEngine:
    """Pillar 3: exact F_2 quadratic carry ideal, Macaulay PC (deg 2, 3), SymPy GF(2) GB, & ANF diffusion."""

    def __init__(self, max_b: int = 12) -> None:
        self.max_b = max(8, min(12, int(max_b)))

    def _audit_pc_case(
        self, label: str, a_val: int, c_val: int, bits_b: int, horizon_l: int
    ) -> Dict[str, object]:
        psys = build_f2_carry_polynomial_system(a_val, c_val, bits_b, horizon_l, dyadic_shell=False)
        exact_surv = strict_ballot_survivor_cone(a_val, c_val, bits_b, horizon_l, excise_cycles=False)
        orbit_viols = (
            verify_orbit_satisfies_f2_system(psys, a_val, c_val, exact_surv[0]) if exact_surv else 0
        )
        prop = run_f2_unit_xor_propagation(psys)
        pc2 = run_f2_macaulay_pc(prop, max_deg=2, max_cols=2500)
        pc3 = run_f2_macaulay_pc(prop, max_deg=3, max_cols=2500)
        gb = run_sympy_gf2_groebner_check(prop, max_vars=20)
        # Verify soundness: no SAT instance may ever be falsely certified UNSAT.
        sound_viols = int(
            bool(exact_surv)
            and (bool(prop["unsat_unit_xor"]) or bool(pc2["pc_unsat_certified"]) or bool(pc3["pc_unsat_certified"]) or bool(gb.get("gb_unsat", False)))
        )
        return {
            "map": label,
            "bits_b": bits_b,
            "horizon_l": horizon_l,
            "exact_has_surv": bool(exact_surv),
            "n_vars_orig": prop["n_vars_orig"],
            "n_vars_elim": prop["n_vars_eliminated"],
            "n_vars_rem": prop["n_vars_remaining"],
            "n_polys_rem": prop["n_polys_remaining"],
            "unsat_unit_xor": prop["unsat_unit_xor"],
            "pc2": pc2,
            "pc3": pc3,
            "gb": gb,
            "orbit_f2_viols": orbit_viols,
            "sound_viols": sound_viols,
            "exact_viols": orbit_viols + sound_viols,
        }

    def run(self) -> Dict[str, object]:
        pc_tasks = tuple(
            chain.from_iterable(
                map(
                    lambda spec: tuple(
                        map(lambda bl: (spec[0], spec[1], spec[2], bl[0], bl[1]), ((3, 6), (3, 7), (4, 6), (4, 7)))
                    ),
                    (("3x+1", 3, 1), ("3x-1", 3, -1), ("3x+5", 3, 5), ("5x+1", 5, 1)),
                )
            )
        )
        pc_rows = tuple(map(lambda t: self._audit_pc_case(*t), pc_tasks))

        # Forward parity-bit ANF diffusion across B in (8, 10, 12), t = 0..16 for all 8 maps.
        b_list = tuple(filter(lambda b: b <= self.max_b, (8, 10, 12)))

        def _anf_b(bits_b: int) -> Dict[str, object]:
            rows_by_map = dict(
                map(
                    lambda spec: (spec[0], forward_parity_anf_diffusion(spec[1], spec[2], bits_b, max_t=16)),
                    _MAP_SPECS_8,
                )
            )
            sat_ts = dict(map(lambda kv: (kv[0], kv[1]["sat_t"]), rows_by_map.items()))
            deg_at_6 = dict(map(lambda kv: (kv[0], kv[1]["rows"][6]["anf_deg"]), rows_by_map.items()))  # type: ignore[index]
            deg_at_12 = dict(map(lambda kv: (kv[0], kv[1]["rows"][12]["anf_deg"]), rows_by_map.items()))  # type: ignore[index]
            return {"bits_b": bits_b, "sat_t_by_map": sat_ts, "deg_t6": deg_at_6, "deg_t12": deg_at_12}

        anf_rows = tuple(map(_anf_b, b_list))
        exact_viols = sum(map(lambda r: int(r["exact_viols"]), pc_rows))
        pos_unsat_pc = tuple(
            filter(
                lambda r: r["map"] == "3x+1" and not bool(r["exact_has_surv"]) and (bool(r["pc2"]["pc_unsat_certified"]) or bool(r["pc3"]["pc_unsat_certified"])),  # type: ignore[index]
                pc_rows,
            )
        )
        # ANF diffusion counts as surviving only if 3x+1 saturates strictly later than ALL foils at every B.
        def _anf_sep(ar: Dict[str, object]) -> bool:
            st = ar["sat_t_by_map"]  # type: ignore[assignment]
            p_sat = st.get("3x+1")
            if p_sat is None:
                return False
            others = tuple(map(lambda k: st.get(k), filter(lambda k: k != "3x+1", st.keys())))
            if any(map(lambda v: v is None, others)):
                return False
            return int(p_sat) > max(map(int, others))  # type: ignore[arg-type]

        anf_sep = bool(anf_rows) and all(map(_anf_sep, anf_rows))
        # Note: B=3,4 L=7 PC2/PC3 refutations on tiny cones are checked directly; report them honestly.
        return {
            "has_sympy": HAS_SYMPY,
            "pc_rows": pc_rows,
            "n_pos_pc23_unsat": len(pos_unsat_pc),
            "anf_diffusion": anf_rows,
            "anf_sep_all_b": anf_sep,
            "exact_viols": exact_viols,
            "survived": bool(anf_sep),
        }


class BitCircuitProofAnalyzer(BaseRoundTriageAnalyzer):
    """Unified 3-pillar analyzer for unwrapped Boolean/ROBDD, `{0,1}` SA-1/MILP, and F_2 PC."""

    @property
    def domain_name(self) -> str:
        return "bit_circuit_proof"

    def _default_config(self) -> BitCircuitProofConfig:
        return BitCircuitProofConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg: BitCircuitProofConfig = config  # type: ignore[assignment]
        mode = str(cfg.mode)
        res_p1 = (
            SurvivorConeBooleanAlgebraEngine(max_b=cfg.max_b, seed=cfg.seed).run()
            if mode in ("anf-robdd", "all")
            else None
        )
        res_p2 = (
            BitAdderPolytopeProofEngine(milp_time_limit=cfg.milp_time_limit, dyadic_max_b=cfg.dyadic_max_b).run()
            if mode in ("sa-milp", "all")
            else None
        )
        res_p3 = (
            F2PolynomialCalculusEngine(max_b=min(cfg.max_b, 12)).run()
            if mode in ("pc-f2", "all")
            else None
        )
        parts = tuple(filter(lambda x: x is not None, (res_p1, res_p2, res_p3)))
        exact_viols = sum(map(lambda p: int(p["exact_viols"]), parts))  # type: ignore[index]
        survived = sum(map(lambda p: 1 if bool(p["survived"]) else 0, parts))  # type: ignore[index]
        return {
            "mode": mode,
            "verdict": "SURVIVED_REQUIRES_GATE_AUDIT" if survived > 0 else "KILLED_FULL_FOIL_MATRIX",
            "survived_pillars": survived,
            "total_pillars": len(parts),
            "exact_viols": exact_viols,
            "collatz_conjecture_closed": False,
            "anf_robdd_pillar": res_p1,
            "sa_milp_pillar": res_p2,
            "pc_f2_pillar": res_p3,
        }


# APAF Bioinformatics | bit_circuit_proof.py | Approved | 2026-12-22
