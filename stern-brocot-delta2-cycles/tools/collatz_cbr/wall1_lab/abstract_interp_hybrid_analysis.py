"""Three-pillar Wall 1 Round 14 facade: Abstract Interpretation & Hybrid Cut-SAT.

Pillar 1 (`StaticAbstractDomainsEngine`):
  Runs polynomial-size O(L^2) (t, m)-partitioned Octagon DBM narrowing, wrapped B-bit
  interval-congruence domains (`K2a` 2-adic loss, `K2b` wrapped -1, `K2c` mod-3 mask),
  and Karr mod-2^k Howell canonical forms across `B = 3..max_b` and all 6 map families.

Pillar 2 (`WordBitNarrowingEngine`):
  Closes `K4`'s bit-mux mass leak with row-scaled word-level McCormick bilinear envelopes
  and Karr `mod 4` bit relations, running alternating fixpoint reduced-product narrowing
  (`LP/OBBT/CG/Balas <-> UP + 2-SAT Bit-Octagon + Karr GF(2) XOR`) with exact `Fraction`
  Farkas verification across `B = 3..max_b` and all 9 raw `SAT` controls.

Pillar 3 (`HybridCutXorSatEngine`):
  Benchmarks hybrid `UP + Bit-Octagon (2-SAT SCC) + Karr GF(2) XOR` proof-logging `1-UIP`
  CDCL (plus shallow depth-2 `UP + XOR + Word-LP` lookahead) head-to-head against pure
  Round 2 CDCL (`lsb`, `vsids`) across `B = 3..max_b`.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain
from typing import Dict, Sequence, Tuple

from .abstract_interp_domains_ops import (
    run_temporal_octagon_narrowing,
    run_wrapped_ic_fixpoint_narrowing,
    verify_bit_octagon_equals_2sat,
    verify_intervals_sound_on_orbits,
)
from .hybrid_cut_sat_ops import (
    HAS_SCIPY,
    run_hybrid_cut_xor_cdcl,
    run_shallow_hybrid_lookahead,
)
from .karr_mod2k_ops import (
    build_abstract_interp_positive_controls,
    karr_verify_join_collapse_mod4,
    karr_verify_odd_c_iso,
)
from .models import ShortcutMap
from .proof_complexity_cuts_ops import build_collatz_tseitin_cnf
from .overnight_common import exact_strict_surv_count as _exact_survivors_count
from .round_triage_common import BaseRoundTriageAnalyzer, BaseSymbolicTriageEngine
from .word_bit_narrowing_ops import (
    run_fixpoint_narrowing_bit_lp,
    verify_word_mux_mass_leak_diagnostic,
)

try:
    import sympy as _sp  # noqa: F401
    HAS_SYMPY = True
except Exception:
    HAS_SYMPY = False

ABSTRACT_HYBRID_MODE_CHOICES: Tuple[str, ...] = ("symbolic", "domains", "narrowing", "hybrid-sat", "all")

__all__ = (
    "ABSTRACT_HYBRID_MODE_CHOICES",
    "AbstractInterpHybridAnalyzer",
    "AbstractInterpHybridConfig",
    "AbstractInterpSymbolicEngine",
    "HybridCutXorSatEngine",
    "StaticAbstractDomainsEngine",
    "WordBitNarrowingEngine",
)

_UNSAT_MATRIX: Dict[str, Tuple[int, int, Tuple[Tuple[int, int, bool, Tuple[int, ...]], ...]]] = {
    "3x+1": (3, 1, ((3, 7, False, ()), (4, 7, False, ()), (5, 59, True, ()), (6, 54, True, ()), (7, 51, True, ()), (8, 40, True, ()), (9, 40, True, ()))),
    "3x-1_exc": (3, -1, ((3, 3, False, (1, 5, 17)), (4, 5, False, (1, 5, 17)), (5, 10, True, (1, 5, 17)), (6, 12, True, (1, 5, 17)), (7, 18, True, (1, 5, 17)), (8, 43, True, (1, 5, 17)), (9, 50, True, (1, 5, 17)))),
    "3x+5_exc": (3, 5, ((3, 35, False, ()), (4, 35, False, ()), (5, 13, True, ()), (6, 13, True, ()), (7, 27, True, (123,)), (8, 59, True, (171,)), (9, 54, True, (259,)))),
    "3x+17": (3, 17, ((3, 5, False, ()), (4, 16, False, ()), (5, 15, True, ()), (6, 16, True, ()), (7, 24, True, ()), (8, 29, True, ()), (9, 78, True, ()))),
    "3x+9": (3, 9, ((3, 7, False, ()), (4, 7, False, ()), (5, 13, True, ()), (6, 10, True, ()), (7, 67, True, ()), (8, 65, True, ()), (9, 65, True, ()))),
    "5x+1": (5, 1, ((3, 7, False, ()), (4, 27, False, ()), (5, 24, True, ()), (6, 15, True, ()), (7, 27, True, ()), (8, 37, True, ()), (9, 51, True, ()))),
}

_SAT_CONTROLS: Tuple[Tuple[str, int, int, int, int, bool, int], ...] = (
    ("3x+1_sat_B3_L6", 3, 1, 3, 6, False, 7),
    ("3x+1_sat_B5_L20", 3, 1, 5, 20, False, 27),
    ("3x-1_raw_sat_B3_L7", 3, -1, 3, 7, False, 1),
    ("3x-1_raw_sat_B5_L10", 3, -1, 5, 10, True, 17),
    ("3x+5_raw_sat_B3_L34", 3, 5, 3, 34, False, 3),
    ("3x+5_raw_sat_B7_L27", 3, 5, 7, 27, True, 123),
    ("3x+5_raw_sat_B9_L54", 3, 5, 9, 54, True, 259),
    ("3x+17_sat_B5_L10", 3, 17, 5, 10, False, 11),
    ("5x+1_sat_B4_L7", 5, 1, 4, 7, False, 9),
)

_FOIL_LABELS: Tuple[str, ...] = ("3x-1_exc", "3x+5_exc", "3x+17", "3x+9", "5x+1")
_A3_COPRIME_FOILS: Tuple[str, ...] = ("3x-1_exc", "3x+5_exc", "3x+17")


@dataclass(frozen=True)
class AbstractInterpHybridConfig:
    """Configuration for Round 14 abstract interpretation & hybrid Cut-SAT."""

    mode: str = "all"
    max_b: int = 9
    max_k_karr: int = 6
    max_narrow_rounds: int = 4
    max_conflicts: int = 2048
    maps: Tuple[str, ...] = ()
    seed: int = 42


def _build_cases(max_b: int, maps: Tuple[str, ...] = ()) -> Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...]], ...]:
    allow = frozenset(maps)

    def _one_map(kv: Tuple[str, Tuple[int, int, Tuple[Tuple[int, int, bool, Tuple[int, ...]], ...]]]) -> Tuple[Tuple[str, int, int, int, int, bool, Tuple[int, ...]], ...]:
        lbl, (av, cv, specs) = kv
        if allow and lbl not in allow:
            return ()
        return tuple(map(lambda sp: (lbl, av, cv, sp[0], sp[1], sp[2], sp[3]), filter(lambda sp: sp[0] <= max_b, specs)))

    return tuple(chain.from_iterable(map(_one_map, _UNSAT_MATRIX.items())))


def _sat_controls_for_maps(max_b: int, maps: Tuple[str, ...] = ()) -> Tuple[Tuple[str, int, int, int, int, bool, int], ...]:
    allow = frozenset(maps)

    def _keep(c: Tuple[str, int, int, int, int, bool, int]) -> bool:
        if c[3] > max_b:
            return False
        if not allow:
            return True
        return any(map(lambda m: c[0].startswith(m.split("_")[0] + "_"), allow))

    return tuple(filter(_keep, _SAT_CONTROLS))


class AbstractInterpSymbolicEngine(BaseSymbolicTriageEngine):
    """Certify 5-minute paper kill filters `K1`--`K7` and planted positive controls."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> Dict[str, object]:
        """Run exact `K1`--`K7` certification (`BaseSymbolicTriageEngine` contract)."""
        return AbstractInterpSymbolicEngine.run(max_k_karr=min(6, max(4, int(horizon_l))))

    @staticmethod
    def run(max_k_karr: int = 6) -> Dict[str, object]:
        # K1a: Boolean Octagon DBM strong closure equals 2-SAT implication closure on small CNF.
        c_small = build_collatz_tseitin_cnf(3, 1, 3, 2, dyadic_shell=False, add_v2_runs=True)
        # Keep only first 24 variables for fast 48x48 Warshall exact verification.
        nv_s = min(24, int(c_small["n_vars"]))  # type: ignore[arg-type]
        sub_cls = tuple(filter(lambda cl: 1 <= len(cl) <= 2 and all(map(lambda lt: abs(lt) <= nv_s, cl)), c_small["clauses"]))  # type: ignore[arg-type]
        k1a = verify_bit_octagon_equals_2sat(sub_cls, nv_s)
        # K2: Wrapped IC 2-adic bit loss, wrapped -1, and mod-3 mask across all 6 maps.
        wic_maps = dict(
            map(
                lambda kv: (kv[0], run_wrapped_ic_fixpoint_narrowing(kv[1][0], kv[1][1], 5, 8, dyadic_shell=True, init_mod2_k=4)),
                _UNSAT_MATRIX.items(),
            )
        )
        k2_viols = sum(map(lambda r: int(not bool(r["k2a_loss_ok"])), wic_maps.values()))
        # K2c separation checks: 3x+1/3x-1/3x+5/3x+17 end at mask 6 ({1,2}), 3x+9 at mask 1 ({0}), 5x+1 at 7 ({0,1,2}).
        m3_ok = (
            wic_maps["3x+1"]["mod3_mask_end"] == 6
            and wic_maps["3x-1_exc"]["mod3_mask_end"] == 6
            and wic_maps["3x+5_exc"]["mod3_mask_end"] == 6
            and wic_maps["3x+17"]["mod3_mask_end"] == 6
        )
        foil3_sep = int(wic_maps["3x+9"]["mod3_mask_end"]) == 1
        foil2_sep = int(wic_maps["5x+1"]["mod3_mask_end"]) == 7
        # K3a: Exact Karr mod-2^k Howell join collapse to mod 4 across all maps.
        k3a_res = tuple(map(lambda kv: (kv[0], karr_verify_join_collapse_mod4(kv[1][0], kv[1][1], max_k=max_k_karr)), _UNSAT_MATRIX.items()))
        k3a_viols = sum(map(lambda p: int(p[1]["k3a_viols"]), k3a_res))  # type: ignore[arg-type]
        k3b_res = karr_verify_odd_c_iso(max_k=max_k_karr)
        k3_viols = k3a_viols + int(k3b_res["k3b_viols"])  # type: ignore[arg-type]
        # K4: Word-level bit-mux mass leak before vs after fix on str_B5_L59.
        k4_res = verify_word_mux_mass_leak_diagnostic()
        k4_viols = int(k4_res["k4_leak_fix_viols"])  # type: ignore[arg-type]
        # Planted positive controls.
        pos_ctrl = build_abstract_interp_positive_controls()
        tot_exact = int(k1a["k1_oct_viols"]) + k2_viols + int(not m3_ok) + k3_viols + k4_viols  # type: ignore[arg-type]
        return {
            "k1a": k1a,
            "k1_oct_viols": int(k1a["k1_oct_viols"]),  # type: ignore[arg-type]
            "k2_wic_viols": k2_viols + int(not m3_ok),
            "k2_mod3_masks": dict(map(lambda kv: (kv[0], kv[1]["mod3_mask_end"]), wic_maps.items())),
            "k2_wrap_neg1_fixed": dict(map(lambda kv: (kv[0], kv[1]["wrap_neg1_fixed"]), wic_maps.items())),
            "k3a_by_map": dict(map(lambda p: (p[0], p[1]["k3a_viols"]), k3a_res)),
            "k3b": k3b_res,
            "k3_karr_viols": k3_viols,
            "k4_leak_diag": k4_res,
            "k4_leak_fix_viols": k4_viols,
            "positive_controls": pos_ctrl,
            "positive_controls_ok": bool(pos_ctrl["positive_controls_ok"]),
            "foil2_separated": foil2_sep,
            "foil3_mod3_separated": foil3_sep,
            "exact_viols": tot_exact,
        }


class StaticAbstractDomainsEngine:
    """Pillar 1: O(L^2) (t, m)-partitioned Octagon DBM & WIC narrowing across B = 3..max_b."""

    @staticmethod
    def run(cfg: AbstractInterpHybridConfig) -> Dict[str, object]:
        cases = _build_cases(cfg.max_b, cfg.maps)

        def _one(sp: Tuple[str, int, int, int, int, bool, Tuple[int, ...]]) -> Dict[str, object]:
            lbl, av, cv, bb, hl, dy, exc = sp
            oct_r = run_temporal_octagon_narrowing(av, cv, bb, hl, dyadic_shell=dy)
            wic_r = run_wrapped_ic_fixpoint_narrowing(av, cv, bb, hl, dyadic_shell=dy, init_mod2_k=4)
            return {
                "map": lbl, "bits_b": bb, "horizon_l": hl, "dyadic": dy,
                "oct_is_bot": bool(oct_r["is_bot"]),
                "n_active_cells": int(oct_r.get("n_active_cells", 0)),  # type: ignore[arg-type]
                "hi_last_bits": int(oct_r["hi_by_t"][-1]).bit_length() if oct_r["hi_by_t"] else 0,  # type: ignore[index,arg-type]
                "unpart_hi_bits": int(oct_r.get("unpart_hi_last", 0)).bit_length(),  # type: ignore[arg-type]
                "mod3_mask_end": wic_r["mod3_mask_end"],
                "k2a_loss_ok": bool(wic_r["k2a_loss_ok"]),
            }

        rows = tuple(map(_one, cases))
        sat_sel = _sat_controls_for_maps(cfg.max_b, cfg.maps)

        def _chk_sat(ctrl: Tuple[str, int, int, int, int, bool, int]) -> Tuple[int, int]:
            _, av, cv, bb, hl, dy, x0 = ctrl
            oct_r = run_temporal_octagon_narrowing(av, cv, bb, hl, dyadic_shell=dy)
            if bool(oct_r["is_bot"]):
                return (1, 1)
            sv = verify_intervals_sound_on_orbits(oct_r["lo_by_t"], oct_r["hi_by_t"], av, cv, (x0,), hl)  # type: ignore[arg-type]
            return (sv, 0)

        sat_checks = tuple(map(_chk_sat, sat_sel))
        s_viols = sum(map(lambda p: p[0], sat_checks))
        f_refs = sum(map(lambda p: p[1], sat_checks))
        pos_dy_bot = sum(map(lambda r: int(r["map"] == "3x+1" and bool(r["dyadic"]) and bool(r["oct_is_bot"])), rows))
        survived = (s_viols == 0 and f_refs == 0 and pos_dy_bot > 0)
        return {
            "n_cases": len(rows),
            "pos_dy_bot": pos_dy_bot,
            "sound_viols": s_viols,
            "false_refutes": f_refs,
            "rows": rows,
            "survived": survived,
        }


class WordBitNarrowingEngine:
    """Pillar 2: Word-envelope + McCormick + Karr mod-4 fixpoint reduced-product narrowing."""

    @staticmethod
    def run(cfg: AbstractInterpHybridConfig) -> Dict[str, object]:
        if not HAS_SCIPY:
            return {"has_scipy": False, "n_cases": 0, "rows": (), "survived": False, "sound_viols": 0, "false_refutes": 0, "farkas_unverified": 0, "pos_dy_exact_unsat": 0}
        # Evaluate 3x+1, 3x-1_exc, 3x+5_exc, 3x+17, 3x+9, 5x+1 across B = 3..max_b.
        cases = _build_cases(cfg.max_b, cfg.maps)

        def _one(sp: Tuple[str, int, int, int, int, bool, Tuple[int, ...]]) -> Dict[str, object]:
            lbl, av, cv, bb, hl, dy, exc = sp
            n_surv = _exact_survivors_count(av, cv, bb, hl, dy, exc)
            res = run_fixpoint_narrowing_bit_lp(
                av, cv, bb, hl, dyadic_shell=dy, excise_x0=exc,
                max_narrow_rounds=cfg.max_narrow_rounds, verify_orbits=(),
            )
            f_ref = int(n_surv > 0 and "UNSAT" in str(res["lp_status"]))
            return {"map": lbl, "bits_b": bb, "horizon_l": hl, "dyadic": dy, "n_surv_exact": n_surv, "false_refute": f_ref, **res}

        rows = tuple(map(_one, cases))
        sat_sel = _sat_controls_for_maps(cfg.max_b, cfg.maps)

        def _sat(ctrl: Tuple[str, int, int, int, int, bool, int]) -> Dict[str, object]:
            lbl, av, cv, bb, hl, dy, x0 = ctrl
            # Skip very deep SAT controls (> 50) only if unnecessary; all SAT controls here have L <= 54.
            res = run_fixpoint_narrowing_bit_lp(av, cv, bb, hl, dyadic_shell=dy, max_narrow_rounds=min(2, cfg.max_narrow_rounds), verify_orbits=(x0,))
            return {"case": lbl, "lp_status": res["lp_status"], "sound_viols": int(res["sound_viols"]), "false_refute": int("UNSAT" in str(res["lp_status"]))}

        sat_rows = tuple(map(_sat, sat_sel))
        s_viols = sum(map(lambda r: int(r["sound_viols"]), rows)) + sum(map(lambda r: int(r["sound_viols"]), sat_rows))  # type: ignore[arg-type]
        f_refs = sum(map(lambda r: int(r["false_refute"]), rows)) + sum(map(lambda r: int(r["false_refute"]), sat_rows))  # type: ignore[arg-type]
        du = sum(map(lambda r: int(r["dual_unverified"]), rows))  # type: ignore[arg-type]
        pos_dy = tuple(filter(lambda r: r["map"] == "3x+1" and bool(r["dyadic"]), rows))
        pos_dy_unsat = sum(map(lambda r: int("UNSAT" in str(r["lp_status"]) and bool(r["exact_farkas_valid"])), pos_dy))
        foil_dy_unsat = sum(map(lambda r: int(r["map"] in _A3_COPRIME_FOILS and bool(r["dyadic"]) and "UNSAT" in str(r["lp_status"]) and bool(r["exact_farkas_valid"])), rows))
        # Genuine monotone survival requires 3x+1 dyadic exact UNSAT while a=3 coprime foils are not uniformly closed.
        pos_drops = tuple(map(lambda r: (int(r["bits_b"]), float(r["w_sum_drop"])), filter(lambda r: r.get("final_w_sum") is not None, pos_dy)))  # type: ignore[arg-type]
        neg_drops = dict(map(lambda r: (int(r["bits_b"]), float(r["w_sum_drop"])), filter(lambda r: r["map"] == "3x-1_exc" and bool(r["dyadic"]) and r.get("final_w_sum") is not None, rows)))  # type: ignore[arg-type]
        drop_sep = len(pos_drops) >= 3 and all(map(lambda bd: bd[0] in neg_drops and bd[1] > neg_drops[bd[0]] + 1.0, pos_drops))
        survived = (s_viols == 0 and f_refs == 0 and du == 0 and ((pos_dy_unsat >= 2 and pos_dy_unsat > foil_dy_unsat) or drop_sep))
        return {
            "has_scipy": True,
            "n_cases": len(rows),
            "n_sat_controls": len(sat_rows),
            "pos_dy_exact_unsat": pos_dy_unsat,
            "foil_dy_exact_unsat": foil_dy_unsat,
            "drop_sep": drop_sep,
            "sound_viols": s_viols,
            "false_refutes": f_refs,
            "farkas_unverified": du,
            "rows": rows,
            "sat_controls": sat_rows,
            "survived": survived,
        }


class HybridCutXorSatEngine:
    """Pillar 3: Hybrid `UP + Bit-Octagon + Karr GF(2) XOR` CDCL vs pure Round 2 CDCL."""

    @staticmethod
    def run(cfg: AbstractInterpHybridConfig) -> Dict[str, object]:
        cases = _build_cases(cfg.max_b, cfg.maps)

        def _one(sp: Tuple[str, int, int, int, int, bool, Tuple[int, ...]]) -> Dict[str, object]:
            lbl, av, cv, bb, hl, dy, exc = sp
            n_surv = _exact_survivors_count(av, cv, bb, hl, dy, exc)
            res = run_hybrid_cut_xor_cdcl(av, cv, bb, hl, dyadic_shell=dy, excise_x0=exc, max_conflicts=cfg.max_conflicts)
            f_ref = int(n_surv > 0 and res["hybrid_lsb_status"] == "UNSAT")
            return {"map": lbl, "bits_b": bb, "horizon_l": hl, "dyadic": dy, "n_surv_exact": n_surv, "false_refute": f_ref, **res}

        rows = tuple(map(_one, cases))
        sat_sel = _sat_controls_for_maps(cfg.max_b, cfg.maps)
        sat_rows = tuple(
            map(
                lambda c: (
                    c[0],
                    (r := run_hybrid_cut_xor_cdcl(c[1], c[2], c[3], c[4], dyadic_shell=c[5], max_conflicts=cfg.max_conflicts))["hybrid_lsb_status"],
                    int(r["hybrid_lsb_status"] == "UNSAT"),
                ),
                sat_sel,
            )
        )
        # Shallow depth-2 `UP + XOR + Word-LP` lookahead on 3x+1 & 3x-1_exc / 3x+5_exc at B = 5, 6.
        allow_m = frozenset(cfg.maps)
        la_specs = tuple(
            filter(
                lambda s: s[0] <= cfg.max_b and ((not allow_m) or s[5] in allow_m),
                ((5, 3, 1, 59, True, "3x+1"), (6, 3, 1, 54, True, "3x+1"), (5, 3, -1, 10, True, "3x-1_exc"), (5, 3, 5, 13, True, "3x+5_exc")),
            )
        )
        lookahead = tuple(
            map(
                lambda s: {"map": s[5], "bits_b": s[0], "horizon_l": s[3], **run_shallow_hybrid_lookahead(s[1], s[2], s[0], s[3], dyadic_shell=s[4], depth=2)},
                la_specs,
            )
        )
        p_errs = sum(map(lambda r: int(r["proof_verify_errors"]), rows))  # type: ignore[arg-type]
        f_refs = sum(map(lambda r: int(r["false_refute"]), rows)) + sum(map(lambda t: t[2], sat_rows))  # type: ignore[arg-type]
        pos_dy = tuple(filter(lambda r: r["map"] == "3x+1" and bool(r["dyadic"]), rows))
        root_pos = sum(map(lambda r: int(r["root_status"] == "UNSAT"), pos_dy))
        # Check whether hybrid beats pure CDCL strictly more on 3x+1 than all a=3 coprime foils across B = 5..max_b.
        pos_ratios = dict(map(lambda r: (int(r["bits_b"]), float(r["conflict_ratio_lsb"])), filter(lambda r: r["hybrid_lsb_status"] == "UNSAT" and r["pure_lsb_status"] == "UNSAT", pos_dy)))  # type: ignore[arg-type]
        foil_ratios: Dict[str, Dict[int, float]] = {}
        reduce(
            lambda _u, r: foil_ratios.setdefault(str(r["map"]), {}).__setitem__(int(r["bits_b"]), float(r["conflict_ratio_lsb"])) if (r["map"] in _A3_COPRIME_FOILS and bool(r["dyadic"]) and r["hybrid_lsb_status"] == "UNSAT" and r["pure_lsb_status"] == "UNSAT") else None,  # type: ignore[arg-type]
            rows,
            None,
        )
        ratio_sep = len(pos_ratios) >= 3 and all(
            map(lambda b: pos_ratios[b] < min(map(lambda fl: foil_ratios.get(fl, {}).get(b, 0.0), _A3_COPRIME_FOILS)) - 0.15, pos_ratios.keys())
        )
        survived = (p_errs == 0 and f_refs == 0 and (root_pos > 0 or ratio_sep))
        return {
            "n_cases": len(rows),
            "proof_verify_errors": p_errs,
            "false_refutes": f_refs,
            "root_pos_dy_unsat": root_pos,
            "ratio_sep": ratio_sep,
            "rows": rows,
            "sat_controls": tuple(map(lambda t: {"case": t[0], "status": t[1], "false_refute": t[2]}, sat_rows)),
            "lookahead": lookahead,
            "survived": survived,
        }


class AbstractInterpHybridAnalyzer(BaseRoundTriageAnalyzer):
    """Unified Round 14 analyser for Abstract Interpretation & Hybrid Cut-SAT."""

    @property
    def domain_name(self) -> str:
        return "abstract_interp_hybrid_analysis"

    def _default_config(self) -> AbstractInterpHybridConfig:
        return AbstractInterpHybridConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg: AbstractInterpHybridConfig = config  # type: ignore[assignment]
        mode = cfg.mode
        if mode not in ABSTRACT_HYBRID_MODE_CHOICES:
            raise ValueError(f"Unsupported mode: {mode}")
        out: Dict[str, object] = {"mode": mode, "max_b": cfg.max_b, "has_scipy": HAS_SCIPY, "has_sympy": HAS_SYMPY}
        sym = AbstractInterpSymbolicEngine.run(max_k_karr=cfg.max_k_karr)
        out["symbolic"] = sym
        survived_flags = []
        s_viols = 0
        f_refs = 0
        du = 0
        p_errs = 0
        if mode in ("domains", "all"):
            p1 = StaticAbstractDomainsEngine.run(cfg)
            out["domains"] = p1
            survived_flags.append(bool(p1["survived"]))
            s_viols += int(p1["sound_viols"])  # type: ignore[arg-type]
            f_refs += int(p1["false_refutes"])  # type: ignore[arg-type]
        if mode in ("narrowing", "all"):
            p2 = WordBitNarrowingEngine.run(cfg)
            out["narrowing"] = p2
            survived_flags.append(bool(p2["survived"]))
            s_viols += int(p2["sound_viols"])  # type: ignore[arg-type]
            f_refs += int(p2["false_refutes"])  # type: ignore[arg-type]
            du += int(p2["farkas_unverified"])  # type: ignore[arg-type]
        if mode in ("hybrid-sat", "all"):
            p3 = HybridCutXorSatEngine.run(cfg)
            out["hybrid_sat"] = p3
            survived_flags.append(bool(p3["survived"]))
            f_refs += int(p3["false_refutes"])  # type: ignore[arg-type]
            p_errs += int(p3["proof_verify_errors"])  # type: ignore[arg-type]
        n_surv = sum(map(int, survived_flags))
        tot_exact = int(sym["exact_viols"]) + s_viols + f_refs + p_errs  # type: ignore[arg-type]
        clean = (
            tot_exact == 0
            and bool(sym["positive_controls_ok"])
            and bool(sym["foil2_separated"])
            and bool(sym["foil3_mod3_separated"])
        )
        verdict = "CANDIDATE_SURVIVED_AUDIT_REQUIRED" if (n_surv > 0 and clean) else "KILLED_FULL_FOIL_MATRIX"
        out.update({
            "domain": self.domain_name,
            "verdict": verdict,
            "survived_pillars": n_surv,
            "exact_viols": tot_exact,
            "k1_oct_viols": int(sym["k1_oct_viols"]),  # type: ignore[arg-type]
            "k2_wic_viols": int(sym["k2_wic_viols"]),  # type: ignore[arg-type]
            "k3_karr_viols": int(sym["k3_karr_viols"]),  # type: ignore[arg-type]
            "k4_leak_fix_viols": int(sym["k4_leak_fix_viols"]),  # type: ignore[arg-type]
            "sound_viols": s_viols,
            "false_refutes": f_refs,
            "farkas_unverified": du,
            "proof_verify_errors": p_errs,
            "positive_controls_ok": bool(sym["positive_controls_ok"]),
            "foil2_separated": bool(sym["foil2_separated"]),
            "foil3_mod3_separated": bool(sym["foil3_mod3_separated"]),
            "collatz_conjecture_closed": False,
        })
        return out


# APAF Bioinformatics | abstract_interp_hybrid_analysis.py | Approved | 2026-12-22
