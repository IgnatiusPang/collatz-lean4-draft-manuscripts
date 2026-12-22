"""Three-pillar Round 11 campaign: Chevalley-Warning, Ax-Katz, and Stickelberger.

Symbolic verification (`ChevalleyStickelbergerSymbolicEngine`):
  Certifies `K1`--`K7`: zero-count polarity & carry-circuit overdetermination, wrapped `L <= B`
  Foil-1a lock & `~q` complement control, exact Stickelberger Gauss-sum congruences & surgical
  SymPy Eisenstein-resultant cross-checks, raw-tree `2^L`-reflection `v_{pi_k}` invariance &
  leading-digit parity flip, odd-`c` `2`-adic bijection & `c = 211` (`== 1 mod 210`) control,
  non-Boolean `F_p` full-adder root explosion (`p^4` vs `8`), planted affine subspace positive
  controls, and `Foil 2` (`5x+1`) separation.

Pillar 1 (`AxKatzCarryConeEngine`):
  `1A`: exact degree-sum & Ax-Katz overdetermination audit on unwrapped `B`-bit carry systems.
  `1B`: exact reduced `F_p^{m_p}` (`p in {2, 3, 5, 7}`) indicator polynomial degree, top-degree
  gap, Stickelberger/Ax-Katz bound `mu_Stick`, and `v_p(#S)` defect across `B <= 14` unwrapped
  `S_{B, L}^{(c)}` cones (`L > B`), `~q` complements, `mod16_rand`, and `mod16_binom_rand`.

Pillar 2 (`StickelbergerConeEngine`):
  Exact Eisenstein `v_{pi_k}(E_{p^k}(S; 1))`, leading Stickelberger parity units, even/odd
  Teichmuller character valuations, and binomial-moment filtration depths `h_p(S)` across `12`
  moduli `p^k` (`2^2..2^6, 3^1..3^3, 5^1..5^2, 7^1..7^2`) on unwrapped cones (`L > B`).

Pillar 3 (`StrictBallotResiduePadicEngine`):
  Exact `v_p(N_r(p^k))`, `v_{pi_k}`, leading parity, and Teichmuller moments across unclamped
  `L = 6..18` strict-ballot trees (`full_z`, `low_z`, `out_x`) comparing `3x+1` against `11`
  maps (incl. `3x+211`, `Foil3_c9`, `Foil3_c27`, `5x+1`), `mod16_ballot_rand`, and `ballot2_rand`.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import chain, product
from typing import Dict, Optional, Sequence, Tuple

from .ax_katz_poly_ops import (
    AX_KATZ_PRIMES,
    carry_system_ax_katz_audit,
    fp_full_adder_nonbool_root_count,
    fp_poly_degree_and_ax_katz,
    fp_poly_transform,
    indicator_to_fp_cube,
    min_base_p_digits,
    planted_affine_subspace_cube,
    sample_mod16_binom_random_cone,
    verify_fp_poly_transform_roundtrip,
    vp_int,
)
from .bit_circuit_proof_ops import sample_mod16_matched_random_cone, strict_ballot_survivor_cone
from .coding_delsarte_ops import complement_code, zs_to_codewords
from .covering_system_ops import build_strict_ballot_and_stopping_system, sample_ballot2_random_survivors
from .kloosterman_2adic_ops import sample_mod16_ballot_random
from .round_triage_common import BaseRoundTriageAnalyzer, BaseSymbolicTriageEngine, mean_float
from .stickelberger_padic_ops import (
    HAS_SYMPY,
    STICKELBERGER_MODULI_PK,
    eisenstein_reduce_exp_sum,
    residue_count_padic_summary,
    sympy_verify_eisenstein_resultant,
    verify_stickelberger_gauss_identities,
)

CHEVALLEY_MODE_CHOICES: Tuple[str, ...] = (
    "symbolic", "ax-katz-cone", "stickelberger-cone", "ballot-residue", "all",
)

_MAP_SPECS_9: Tuple[Tuple[str, int, int, bool], ...] = (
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
_P1_FOIL_LABELS: Tuple[Tuple[str, int], ...] = (
    ("3x-1_raw", -1), ("3x-1_exc", -1), ("3x+5", 5), ("3x+13", 13),
    ("3x+17", 17), ("3x-23", -23), ("3x+25", 25),
)
_P3_MAPS: Tuple[Tuple[str, int, int, bool], ...] = (
    ("3x+1", 3, 1, True),
    ("3x-1_raw", 3, -1, False),
    ("3x-1_exc", 3, -1, True),
    ("3x+5", 3, 5, True),
    ("3x+13", 3, 13, True),
    ("3x+17", 3, 17, True),
    ("3x-23", 3, -23, True),
    ("3x+25", 3, 25, True),
    ("3x+211", 3, 211, True),
    ("Foil3_c9", 3, 9, True),
    ("Foil3_c27", 3, 27, True),
    ("5x+1", 5, 1, False),
)
_P3_FOIL_LABELS: Tuple[Tuple[str, int], ...] = (
    ("3x-1_raw", -1), ("3x-1_exc", -1), ("3x+5", 5), ("3x+13", 13), ("3x+17", 17),
    ("3x-23", -23), ("3x+25", 25), ("3x+211", 211), ("Foil3_c9", 9), ("Foil3_c27", 27),
)
_P3_MODULI_PK: Tuple[Tuple[int, int], ...] = (
    (2, 2), (2, 3), (2, 4), (2, 5),
    (3, 1), (3, 2), (3, 3),
    (5, 1), (5, 2),
    (7, 1), (7, 2),
)
_B_SCHEDULE: Tuple[int, ...] = (8, 10, 12, 14)
_HORIZON_SCHEDULE: Tuple[int, ...] = (6, 10, 14, 18, 24, 36, 48, 60, 72)
_P1_METRICS: Tuple[str, ...] = ("top_deg_gap", "monom_density", "vp_count_capped", "ak_defect")
_P2_METRICS: Tuple[str, ...] = ("v_p_capped", "v_pi_is_odd", "parity_sign", "frac_div_p", "mean_vp_nz")
_P2_TEICH_METRICS: Tuple[str, ...] = ("odd_vp_mean", "even_vp_mean", "odd_minus_even_vp", "filtration_depth_hp")
_P3_METRICS: Tuple[str, ...] = ("v_p_capped", "v_pi_is_odd", "parity_sign", "frac_div_p", "mean_vp_nz")
_P3_TEICH_METRICS: Tuple[str, ...] = ("odd_vp_mean", "even_vp_mean", "odd_minus_even_vp", "filtration_depth_hp")

__all__ = (
    "AxKatzCarryConeEngine",
    "CHEVALLEY_MODE_CHOICES",
    "ChevalleyStickelbergerAnalyzer",
    "ChevalleyStickelbergerConfig",
    "ChevalleyStickelbergerSymbolicEngine",
    "StickelbergerConeEngine",
    "StrictBallotResiduePadicEngine",
)


@dataclass(frozen=True)
class ChevalleyStickelbergerConfig:
    """Configuration for Round 11 Chevalley-Warning, Ax-Katz, and Stickelberger triage."""

    mode: str = "all"
    max_b: int = 14
    min_l: int = 6
    max_l: int = 18
    min_pos_surv: int = 5
    seed: int = 42


def _foil_labels_coprime(foils: Sequence[Tuple[str, int]], p: int) -> Tuple[str, ...]:
    return tuple(map(lambda item: item[0], filter(lambda item: (item[1] % p) != 0, foils)))


def _build_cone_slice_cache(max_b: int, min_pos_surv: int, seed: int) -> Tuple[Dict[str, object], ...]:
    b_list = tuple(filter(lambda b: b <= max_b, _B_SCHEDULE))
    pairs = tuple(chain.from_iterable(map(lambda b: tuple(map(lambda lh: (b, lh), _HORIZON_SCHEDULE)), b_list)))

    def _make_entry(bl: Tuple[int, int]) -> Optional[Dict[str, object]]:
        bits_b, horizon_l = bl
        pos_xs = strict_ballot_survivor_cone(3, 1, bits_b, horizon_l, excise_cycles=True)
        if len(pos_xs) < min_pos_surv:
            return None
        n_bits = bits_b - 1
        xs_by_map: Dict[str, Tuple[int, ...]] = {}
        qs_by_map: Dict[str, Tuple[int, ...]] = {}

        def _fill(_u: None, spec: Tuple[str, int, int, bool]) -> None:
            name, av, cv, exc = spec
            xs = pos_xs if name == "3x+1" else strict_ballot_survivor_cone(av, cv, bits_b, horizon_l, excise_cycles=exc)
            xs_by_map[name] = xs
            qs_by_map[name] = zs_to_codewords(xs)
            return None

        reduce(_fill, _MAP_SPECS_9, None)
        comp_pos = complement_code(qs_by_map["3x+1"], n_bits)
        comp_neg = complement_code(qs_by_map["3x-1_exc"], n_bits)
        qs_by_map["3x+1_comp"] = comp_pos
        qs_by_map["3x-1_exc_comp"] = comp_neg
        xs_by_map["3x+1_comp"] = tuple(map(lambda q: (q << 1) | 1, comp_pos))
        xs_by_map["3x-1_exc_comp"] = tuple(map(lambda q: (q << 1) | 1, comp_neg))
        rnd_xs = tuple(
            map(lambda sd: sample_mod16_matched_random_cone(pos_xs, bits_b, seed + bits_b * 1000 + horizon_l * 10 + sd), (0, 1, 2))
        )
        binom_xs = tuple(
            map(lambda sd: sample_mod16_binom_random_cone(pos_xs, bits_b, seed + 777 + bits_b * 1000 + horizon_l * 10 + sd), (0, 1, 2))
        )
        return {
            "bits_b": bits_b,
            "n_bits": n_bits,
            "horizon_l": horizon_l,
            "unwrapped": horizon_l > bits_b,
            "n_pos_surv": len(pos_xs),
            "xs_by_map": xs_by_map,
            "qs_by_map": qs_by_map,
            "rnd_xs": rnd_xs,
            "rnd_qs": tuple(map(zs_to_codewords, rnd_xs)),
            "binom_xs": binom_xs,
            "binom_qs": tuple(map(zs_to_codewords, binom_xs)),
        }

    return tuple(filter(lambda e: e is not None, map(_make_entry, pairs)))  # type: ignore[return-value]


def _check_unwrapped_all_sep(
    rows: Sequence[Dict[str, object]], metric: str, comp_labels: Sequence[str], min_gap: float = 1e-3,
) -> Dict[str, object]:
    if not rows or not comp_labels:
        return {"separated": False, "direction": "none", "n_slices": len(rows), "n_sep_slices": 0, "min_last_gap": 0.0}

    def _dir(sign: float) -> Tuple[bool, int, float]:
        def _one_row(row: Dict[str, object]) -> Tuple[bool, float]:
            vals: Dict[str, float] = row["values"]  # type: ignore[assignment]
            pos_v = float(vals["3x+1"])
            gaps = tuple(map(lambda lbl: sign * (pos_v - float(vals[lbl])), filter(lambda lbl: lbl in vals, comp_labels)))
            if len(gaps) < len(comp_labels):
                return (False, 0.0)
            mg = min(gaps)
            return (mg > min_gap, mg)

        res = tuple(map(_one_row, rows))
        n_ok = sum(map(lambda r: int(r[0]), res))
        max_b = max(map(lambda r: int(r["bits_b"]), rows))  # type: ignore[arg-type]
        high_b_ok = all(map(lambda pair: pair[0][0], filter(lambda pair: int(pair[1]["bits_b"]) == max_b, zip(res, rows))))
        return (n_ok == len(rows) and high_b_ok and len(rows) >= 3, n_ok, float(res[-1][1]))

    hi_ok, hi_n, hi_g = _dir(1.0)
    lo_ok, lo_n, lo_g = _dir(-1.0)
    if hi_ok:
        return {"separated": True, "direction": "pos_gt_foils", "n_slices": len(rows), "n_sep_slices": hi_n, "min_last_gap": round(hi_g, 6)}
    if lo_ok:
        return {"separated": True, "direction": "pos_lt_foils", "n_slices": len(rows), "n_sep_slices": lo_n, "min_last_gap": round(lo_g, 6)}
    return {"separated": False, "direction": "none", "n_slices": len(rows), "n_sep_slices": max(hi_n, lo_n), "min_last_gap": round(max(hi_g, lo_g), 6)}


def _check_monotone_l_sep(
    by_sys: Dict[str, Dict[int, float]], comp_labels: Sequence[str], late_ls: Sequence[int], min_last: float = 1e-3,
) -> Dict[str, object]:
    pos_map = by_sys.get("3x+1", {})
    eff_ls = tuple(filter(lambda lh: lh in pos_map, late_ls))
    if len(eff_ls) < 3 or not comp_labels:
        return {"separated": False, "direction": "none", "min_last_gap": 0.0, "late_ls": list(eff_ls)}

    def _dir(sign: float) -> Tuple[bool, float]:
        def _one(lbl: str) -> Tuple[bool, float]:
            om = by_sys.get(lbl, {})
            gaps = tuple(map(lambda lh: sign * (pos_map[lh] - om[lh]), filter(lambda lh: lh in om, eff_ls)))
            if len(gaps) < 3:
                return (False, 0.0)
            return (all(map(lambda g: g > 1e-4, gaps)) and gaps[-1] >= gaps[0] - 1e-9 and gaps[-1] >= min_last, gaps[-1])

        res = tuple(map(_one, comp_labels))
        return (all(map(lambda r: r[0], res)), min(map(lambda r: r[1], res)))

    hi_ok, hi_g = _dir(1.0)
    lo_ok, lo_g = _dir(-1.0)
    if hi_ok:
        return {"separated": True, "direction": "pos_gt_foils", "min_last_gap": round(hi_g, 6), "late_ls": list(eff_ls)}
    if lo_ok:
        return {"separated": True, "direction": "pos_lt_foils", "min_last_gap": round(lo_g, 6), "late_ls": list(eff_ls)}
    return {"separated": False, "direction": "none", "min_last_gap": round(max(hi_g, lo_g), 6), "late_ls": list(eff_ls)}


class ChevalleyStickelbergerSymbolicEngine(BaseSymbolicTriageEngine):
    """Exact certification of `K1`--`K7` analytical obstructions and positive controls."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> Dict[str, object]:
        """Run exact `K1`--`K7` analytical certification (`BaseSymbolicTriageEngine` contract)."""
        _ = horizon_l
        return ChevalleyStickelbergerSymbolicEngine.run()

    @staticmethod
    def run() -> Dict[str, object]:
        # K1: planted affine subspaces + numpy/stdlib parity + carry-system overdetermination.
        def _check_planted(pmc: Tuple[int, int, int]) -> Tuple[int, int]:
            p_i, m_i, codim = pmc
            cube, cnt = planted_affine_subspace_cube(p_i, m_i, codim=codim)
            coeffs_fast = fp_poly_transform(cube, p_i, m_i)
            coeffs_std = fp_poly_transform(cube, p_i, m_i, force_stdlib=True) if len(cube) <= 128 else coeffs_fast
            rt_v = verify_fp_poly_transform_roundtrip(cube, coeffs_fast, p_i, m_i, n_samples=24)
            ak = fp_poly_degree_and_ax_katz(coeffs_fast, p_i, m_i, cnt)
            bad = int(coeffs_fast != coeffs_std) + rt_v + int(ak["ak_bound_viols"])
            min_mu = 2 if p_i in (2, 3) else 1
            pos_ok = int(int(ak["mu_stick"]) >= min_mu and int(ak["vp_count"]) >= 2)
            return (bad, pos_ok)

        planted_res = tuple(map(_check_planted, ((2, 6, 2), (3, 5, 1), (5, 3, 1), (7, 3, 1))))
        carry_audits = tuple(
            map(lambda bl: carry_system_ax_katz_audit(3, 1, bl[0], bl[1]), ((3, 6), (4, 6), (5, 8)))
        )
        k1_viols = sum(map(lambda r: r[0], planted_res)) + sum(map(lambda a: int(not bool(a["overdetermined_all"])), carry_audits))
        positive_ok = all(map(lambda r: r[1] == 1, planted_res))

        # K2: wrapped L <= B lock (`3x+1_raw` vs `3x-1_raw`) & `~q` complement control.
        pos_w = strict_ballot_survivor_cone(3, 1, 8, 6, excise_cycles=False)
        neg_w = strict_ballot_survivor_cone(3, -1, 8, 6, excise_cycles=False)
        pq_w = zs_to_codewords(pos_w)
        nq_w = zs_to_codewords(neg_w)
        qp_comp = complement_code(pq_w, 7)
        k2_lock_v = int(len(pos_w) != len(neg_w)) + int(nq_w != qp_comp)
        c_pos_d2 = fp_poly_transform(indicator_to_fp_cube(pq_w, 2, 7), 2, 7)
        c_cmp_d2 = fp_poly_transform(indicator_to_fp_cube(qp_comp, 2, 7), 2, 7)
        ak_p2 = fp_poly_degree_and_ax_katz(c_pos_d2, 2, 7, len(pq_w))
        ak_c2 = fp_poly_degree_and_ax_katz(c_cmp_d2, 2, 7, len(qp_comp))
        k2_d2_v = int(ak_p2["poly_deg"] != ak_c2["poly_deg"] or ak_p2["vp_count"] != ak_c2["vp_count"])
        k2_eis_v = sum(
            map(
                lambda pk: int(
                    residue_count_padic_summary(pos_w, pk[0], pk[1])["v_pi"]
                    != residue_count_padic_summary(neg_w, pk[0], pk[1])["v_pi"]
                ),
                ((2, 2), (2, 3), (3, 1), (3, 2), (5, 1), (7, 1)),
            )
        )
        k2_viols = k2_lock_v + k2_d2_v + k2_eis_v

        # K3: exact Stickelberger Gauss-sum congruences & surgical SymPy resultant check.
        def _stick_p(p_i: int) -> int:
            sample = tuple(map(lambda r: (r * r + 3 * r + 1) % (p_i + 4), range(p_i)))
            return int(verify_stickelberger_gauss_identities(p_i, sample, prec_k=4)["stick_viols"])

        k3_gauss_v = sum(map(_stick_p, (3, 5, 7)))
        pos_t8 = build_strict_ballot_and_stopping_system(3, 1, 8, excise_poles=True)["aper_z"]
        k3_sym_v = sum(
            map(
                lambda pk: int(sympy_verify_eisenstein_resultant(residue_count_padic_summary(pos_t8, pk[0], pk[1])["counts_mod_pk"], pk[0], pk[1])["viols"]),  # type: ignore[arg-type]
                ((2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1)),
            )
        )
        k3_viols = k3_gauss_v + k3_sym_v

        # K4: raw-tree 2^L-reflection v_{pi_k} invariance & leading-digit parity flip.
        def _check_k4_l(lh: int) -> int:
            rp = build_strict_ballot_and_stopping_system(3, 1, lh, excise_poles=False)["raw_z"]
            rn = build_strict_ballot_and_stopping_system(3, -1, lh, excise_poles=False)["raw_z"]

            def _pk(pk_t: Tuple[int, int]) -> int:
                p_i, k_i = pk_t
                sp = residue_count_padic_summary(rp, p_i, k_i)
                sn = residue_count_padic_summary(rn, p_i, k_i)
                if bool(sp["is_exact_zero"]) and bool(sn["is_exact_zero"]):
                    return 0
                if bool(sp["is_exact_zero"]) != bool(sn["is_exact_zero"]):
                    return 1
                v_p_i = int(sp["v_pi"])
                exp_lead = (((-1) ** v_p_i) * int(sp["lead_digit"])) % p_i
                return int(v_p_i != int(sn["v_pi"]) or int(sn["lead_digit"]) != exp_lead)

            return sum(map(_pk, ((2, 2), (2, 3), (3, 1), (3, 2), (5, 1), (5, 2), (7, 1))))

        k4_viols = sum(map(_check_k4_l, (8, 10)))

        # K5: odd-c 2-adic bijection & c = 211 (== 1 mod 210) rational-root vs integer-leaf check.
        base_10 = build_strict_ballot_and_stopping_system(3, 1, 10, excise_poles=False)["raw_z"]
        base_2h = tuple(map(lambda k: tuple(sorted(Counter(map(lambda z: z % (1 << k), base_10)).values())), (2, 3, 4)))

        def _check_k5_c(c_val: int) -> int:
            rc = build_strict_ballot_and_stopping_system(3, c_val, 10, excise_poles=False)["raw_z"]
            ch = tuple(map(lambda k: tuple(sorted(Counter(map(lambda z: z % (1 << k), rc)).values())), (2, 3, 4)))
            return int(ch != base_2h)

        k5_biject_v = sum(map(_check_k5_c, (-1, 5, 13, 17, -23, 25, 211, 9, 27)))
        r211_10 = build_strict_ballot_and_stopping_system(3, 211, 10, excise_poles=False)["raw_z"]
        z_breaks_211 = any(
            map(
                lambda p_i: Counter(map(lambda z: z % p_i, base_10)) != Counter(map(lambda z: z % p_i, r211_10)),
                (3, 5, 7),
            )
        )
        # Rational root alpha_L^{(211)} == 211 * alpha_L^{(+1)} == alpha_L^{(+1)} mod {5, 7}.
        c_word_sample = (1, 1, 0, 1, 0, 1, 1)
        cw_pos = reduce(lambda acc, b: ((3 * acc[0] + acc[1]) if b else (2 * acc[0]), 2 * acc[1]), c_word_sample, (0, 1))[0]
        k5_alpha_211_v = sum(map(lambda p_i: int(((211 * cw_pos) - cw_pos) % p_i != 0), (5, 7)))
        k5_viols = k5_biject_v + k5_alpha_211_v

        # K6: non-Boolean F_p full-adder roots (`p^4` vs `8`) and `p | c` divisibility check.
        nb_checks = tuple(map(fp_full_adder_nonbool_root_count, (3, 5, 7)))
        k6_viols = sum(map(lambda r: int(not bool(r["ok"])), nb_checks))

        # K7: Foil 2 (`5x+1`) mod-4 leaf support & p = 5 separation.
        z8_f2 = build_strict_ballot_and_stopping_system(5, 1, 8, excise_poles=False)["raw_z"]
        z8_pos_r = build_strict_ballot_and_stopping_system(3, 1, 8, excise_poles=False)["raw_z"]
        f2_mod4_diff = frozenset(map(lambda z: z & 3, z8_f2)) != frozenset(map(lambda z: z & 3, z8_pos_r))
        foil2_sep = bool(f2_mod4_diff or (Counter(map(lambda z: z % 5, z8_f2)) != Counter(map(lambda z: z % 5, z8_pos_r))))

        exact_viols = k1_viols + k2_viols + k3_viols + k4_viols + k5_viols + k6_viols
        return {
            "has_sympy": HAS_SYMPY,
            "k1_ak_viols": k1_viols,
            "k2_wrap_compl_viols": k2_viols,
            "k3_stick_viols": k3_viols,
            "k4_refl_viols": k4_viols,
            "k5_odd_c_viols": k5_viols,
            "k6_nonbool_viols": k6_viols,
            "k5_z_breaks_211_cov": z_breaks_211,
            "nonbool_root_counts": list(nb_checks),
            "carry_audits_k1": list(carry_audits),
            "positive_controls_ok": positive_ok,
            "foil2_separated": foil2_sep,
            "exact_viols": exact_viols,
        }


class AxKatzCarryConeEngine:
    """Pillar 1: carry-circuit overdetermination (`1A`) and reduced `F_p^{m_p}` Ax-Katz defects (`1B`)."""

    @staticmethod
    def run(cfg: ChevalleyStickelbergerConfig, slices: Sequence[Dict[str, object]]) -> Dict[str, object]:
        # 1A: unwrapped carry polynomial system degree-sum audits.
        b_1a = tuple(filter(lambda b: b <= min(cfg.max_b, 8), (3, 4, 5, 6, 7, 8)))
        maps_1a = (("3x+1", 3, 1), ("3x-1_raw", 3, -1), ("3x+5", 3, 5), ("3x+17", 3, 17), ("5x+1", 5, 1))
        bl_pairs_1a = tuple(chain.from_iterable(map(lambda b: ((b, 6), (b, 10)) if b <= 6 else ((b, 10),), b_1a)))
        carry_rows = tuple(
            map(
                lambda item: {
                    "map": item[0][0],
                    **carry_system_ax_katz_audit(item[0][1], item[0][2], item[1][0], item[1][1]),
                },
                product(maps_1a, bl_pairs_1a),
            )
        )
        n_overdet = sum(map(lambda r: int(bool(r["overdetermined_all"])), carry_rows))

        # 1B: exact base-p indicator polynomials on unwrapped L > B slices.
        unwrapped = tuple(filter(lambda s: bool(s["unwrapped"]), slices))
        ak_viols = [0]
        by_prime_rows: Dict[int, Tuple[Dict[str, object], ...]] = {}

        def _eval_prime(p_i: int) -> Tuple[int, Dict[str, object]]:
            comp_labels = _foil_labels_coprime(_P1_FOIL_LABELS, p_i) + ("mod16_rand", "mod16_binom_rand")
            rows_p = []

            def _eval_slice(sl: Dict[str, object]) -> Dict[str, object]:
                bits_b = int(sl["bits_b"])  # type: ignore[arg-type]
                m_p = min_base_p_digits(1 << (bits_b - 1), p_i)
                qs_by_map: Dict[str, Tuple[int, ...]] = sl["qs_by_map"]  # type: ignore[assignment]
                rnd_qs: Tuple[Tuple[int, ...], ...] = sl["rnd_qs"]  # type: ignore[assignment]
                binom_qs: Tuple[Tuple[int, ...], ...] = sl["binom_qs"]  # type: ignore[assignment]

                def _one_qs(qs: Tuple[int, ...]) -> Dict[str, object]:
                    cube = indicator_to_fp_cube(qs, p_i, m_p)
                    coeffs = fp_poly_transform(cube, p_i, m_p)
                    res = fp_poly_degree_and_ax_katz(coeffs, p_i, m_p, len(qs))
                    ak_viols[0] += int(res["ak_bound_viols"])
                    return res

                per_map = dict(map(lambda kv: (kv[0], _one_qs(kv[1])), qs_by_map.items()))
                r_list = tuple(map(_one_qs, rnd_qs))
                b_list = tuple(map(_one_qs, binom_qs))
                per_map["mod16_rand"] = dict(
                    map(lambda k: (k, round(mean_float(tuple(map(lambda d: float(d[k]), r_list))), 6)), _P1_METRICS)  # type: ignore[arg-type]
                )
                per_map["mod16_binom_rand"] = dict(
                    map(lambda k: (k, round(mean_float(tuple(map(lambda d: float(d[k]), b_list))), 6)), _P1_METRICS)  # type: ignore[arg-type]
                )
                return {
                    "bits_b": bits_b,
                    "horizon_l": int(sl["horizon_l"]),  # type: ignore[arg-type]
                    "m_p": m_p,
                    "n_pos_surv": int(sl["n_pos_surv"]),  # type: ignore[arg-type]
                    "by_map": per_map,
                }

            rows_p_t = tuple(map(_eval_slice, unwrapped))
            sep_by_m = dict(map(lambda mk: (mk, _check_unwrapped_all_sep(tuple(map(lambda r: {"bits_b": r["bits_b"], "values": dict(map(lambda kv: (kv[0], float(kv[1][mk])), r["by_map"].items()))}, rows_p_t)), mk, comp_labels, min_gap=0.05 if mk in ("top_deg_gap", "vp_count_capped", "ak_defect") else 0.01)), _P1_METRICS))
            compl_deltas = tuple(
                map(
                    lambda r: abs(float(r["by_map"]["3x+1"]["top_deg_gap"]) - float(r["by_map"]["3x+1_comp"]["top_deg_gap"])),  # type: ignore[index]
                    rows_p_t,
                )
            )
            sample_last = rows_p_t[-1] if rows_p_t else None
            return (
                p_i,
                {
                    "p": p_i,
                    "comp_labels": list(comp_labels),
                    "n_unwrapped_slices": len(rows_p_t),
                    "max_compl_gap_delta": max(compl_deltas, default=0.0),
                    "separations": sep_by_m,
                    "last_slice": sample_last,
                },
            )

        prime_summaries = dict(map(_eval_prime, AX_KATZ_PRIMES))
        n_sep = sum(
            map(
                lambda ps: sum(map(lambda s: int(bool(s["separated"])), ps["separations"].values())),  # type: ignore[union-attr]
                prime_summaries.values(),
            )
        )
        return {
            "carry_1a_count": len(carry_rows),
            "carry_1a_overdetermined_count": n_overdet,
            "carry_1a_sample": list(carry_rows[:6]),
            "n_unwrapped_slices": len(unwrapped),
            "ak_bound_viols": ak_viols[0],
            "n_separated": n_sep,
            "survived": n_sep > 0,
            "by_prime": prime_summaries,
        }


class StickelbergerConeEngine:
    """Pillar 2: Eisenstein `v_{pi_k}`, Stickelberger parity, and Teichmuller moments on unwrapped cones."""

    @staticmethod
    def run(cfg: ChevalleyStickelbergerConfig, slices: Sequence[Dict[str, object]]) -> Dict[str, object]:
        unwrapped = tuple(filter(lambda s: bool(s["unwrapped"]), slices))
        c_by_map = dict(map(lambda sp: (sp[0], sp[2]), _MAP_SPECS_9))
        c_by_map["3x+1_comp"] = 1
        c_by_map["3x-1_exc_comp"] = -1

        def _eval_pk(pk: Tuple[int, int]) -> Tuple[str, Dict[str, object]]:
            p_i, k_i = pk
            label = f"{p_i}^{k_i}"
            comp_labels = _foil_labels_coprime(_P1_FOIL_LABELS, p_i) + ("mod16_rand", "mod16_binom_rand")
            is_teich = (k_i == 1 and p_i >= 3)
            mkeys = _P2_METRICS + (_P2_TEICH_METRICS if is_teich else ())

            def _eval_slice(sl: Dict[str, object]) -> Dict[str, object]:
                xs_by_map: Dict[str, Tuple[int, ...]] = sl["xs_by_map"]  # type: ignore[assignment]
                rnd_xs: Tuple[Tuple[int, ...], ...] = sl["rnd_xs"]  # type: ignore[assignment]
                binom_xs: Tuple[Tuple[int, ...], ...] = sl["binom_xs"]  # type: ignore[assignment]
                per_map: Dict[str, Dict[str, object]] = dict(
                    map(
                        lambda kv: (kv[0], residue_count_padic_summary(kv[1], p_i, k_i, c_rescale=c_by_map.get(kv[0], 1))),
                        xs_by_map.items(),
                    )
                )
                r_list = tuple(map(lambda xs: residue_count_padic_summary(xs, p_i, k_i), rnd_xs))
                b_list = tuple(map(lambda xs: residue_count_padic_summary(xs, p_i, k_i), binom_xs))
                per_map["mod16_rand"] = dict(
                    map(lambda m: (m, round(mean_float(tuple(map(lambda d: float(d[m]), r_list))), 6)), mkeys)  # type: ignore[arg-type]
                )
                per_map["mod16_binom_rand"] = dict(
                    map(lambda m: (m, round(mean_float(tuple(map(lambda d: float(d[m]), b_list))), 6)), mkeys)  # type: ignore[arg-type]
                )
                slim = dict(
                    map(lambda kv: (kv[0], dict(map(lambda m: (m, float(kv[1][m])), mkeys))), per_map.items())  # type: ignore[arg-type]
                )
                return {
                    "bits_b": int(sl["bits_b"]),  # type: ignore[arg-type]
                    "horizon_l": int(sl["horizon_l"]),  # type: ignore[arg-type]
                    "values_by_map": slim,
                }

            rows_t = tuple(map(_eval_slice, unwrapped))
            seps = dict(map(lambda mk: (mk, _check_unwrapped_all_sep(tuple(map(lambda r: {"bits_b": r["bits_b"], "values": dict(map(lambda kv: (kv[0], float(kv[1][mk])), r["values_by_map"].items()))}, rows_t)), mk, comp_labels, min_gap=0.05)), mkeys))
            return (label, {"p": p_i, "k": k_i, "n_unwrapped_slices": len(rows_t), "separations": seps, "last_slice": rows_t[-1] if rows_t else None})

        by_pk = dict(map(_eval_pk, STICKELBERGER_MODULI_PK))
        n_sep = sum(
            map(
                lambda ps: sum(map(lambda s: int(bool(s["separated"])), ps["separations"].values())),  # type: ignore[union-attr]
                by_pk.values(),
            )
        )
        return {
            "n_unwrapped_slices": len(unwrapped),
            "n_separated": n_sep,
            "survived": n_sep > 0,
            "by_modulus": by_pk,
        }


class StrictBallotResiduePadicEngine:
    """Pillar 3: unclamped `L = 6..18` strict-ballot residue-count `v_p`, Eisenstein, & Teichmuller."""

    @staticmethod
    def run(cfg: ChevalleyStickelbergerConfig) -> Dict[str, object]:
        ls = tuple(range(cfg.min_l, cfg.max_l + 1))
        late_ls = tuple(filter(lambda lh: lh >= max(cfg.min_l, cfg.max_l - 5), ls))
        # Precompute tree data once per (map, L).
        by_l: Dict[int, Dict[str, Dict[str, Tuple[int, ...]]]] = {}
        c_by_map = dict(map(lambda sp: (sp[0], sp[2]), _P3_MAPS))

        def _build_l(lh: int) -> Tuple[int, Dict[str, Dict[str, Tuple[int, ...]]]]:
            out: Dict[str, Dict[str, Tuple[int, ...]]] = {}

            def _one(_u: None, spec: Tuple[str, int, int, bool]) -> None:
                name, av, cv, exc = spec
                tree = build_strict_ballot_and_stopping_system(av, cv, lh, excise_poles=exc)
                az: Tuple[int, ...] = tree["aper_z"]  # type: ignore[assignment]
                ax: Tuple[int, ...] = tree["aper_x"]  # type: ignore[assignment]
                cut = 1 << max(0, lh - 2)
                lz = tuple(filter(lambda z: z < cut, az))
                out[name] = {"full_z": az, "low_z": lz, "out_x": ax}
                return None

            reduce(_one, _P3_MAPS, None)
            pos_z = out["3x+1"]["full_z"]
            m_rnd = sample_mod16_ballot_random(pos_z, lh, cfg.seed + lh * 31)
            z4_pos = tuple(sorted(frozenset(map(lambda z: z & 15, pos_z))))
            b2_rnd = sample_ballot2_random_survivors(4, z4_pos, lh, len(pos_z), cfg.seed + 503 + lh * 31)
            cut = 1 << max(0, lh - 2)
            out["mod16_ballot_rand"] = {
                "full_z": m_rnd,
                "low_z": tuple(filter(lambda z: z < cut, m_rnd)),
                "out_x": m_rnd,
            }
            out["ballot2_rand"] = {
                "full_z": b2_rnd,
                "low_z": tuple(filter(lambda z: z < cut, b2_rnd)),
                "out_x": b2_rnd,
            }
            return (lh, out)

        by_l = dict(map(_build_l, ls))
        channels = ("full_z", "low_z", "out_x")
        sys_names = tuple(map(lambda sp: sp[0], _P3_MAPS)) + ("mod16_ballot_rand", "ballot2_rand")

        def _eval_pk(pk: Tuple[int, int]) -> Tuple[str, Dict[str, object]]:
            p_i, k_i = pk
            label = f"{p_i}^{k_i}"
            comp_labels = _foil_labels_coprime(_P3_FOIL_LABELS, p_i) + ("mod16_ballot_rand", "ballot2_rand")
            is_teich = (k_i == 1 and p_i >= 3)
            mkeys = _P3_METRICS + (_P3_TEICH_METRICS if is_teich else ())

            def _eval_chan(ch: str) -> Tuple[str, Dict[str, object]]:
                series: Dict[str, Dict[str, Dict[int, float]]] = dict(
                    map(lambda m: (m, dict(map(lambda sn: (sn, {}), sys_names))), mkeys)
                )

                def _fill_l(_u: None, lh: int) -> None:
                    l_data = by_l[lh]

                    def _fill_s(_u2: None, sn: str) -> None:
                        vals = l_data[sn][ch]
                        if not vals:
                            return None
                        sm = residue_count_padic_summary(vals, p_i, k_i, c_rescale=c_by_map.get(sn, 1))
                        reduce(lambda _u3, m: series[m][sn].__setitem__(lh, float(sm[m])), mkeys, None)  # type: ignore[arg-type]
                        return None

                    reduce(_fill_s, sys_names, None)
                    return None

                reduce(_fill_l, ls, None)
                seps = dict(
                    map(lambda m: (m, _check_monotone_l_sep(series[m], comp_labels, late_ls, min_last=0.05)), mkeys)
                )
                last_l = ls[-1]
                snap_last = dict(
                    map(
                        lambda sn: (
                            sn,
                            dict(map(lambda m: (m, series[m][sn].get(last_l, 0.0)), mkeys)),
                        ),
                        ("3x+1", "3x-1_exc", "3x+5", "3x+17", "3x+211", "Foil3_c9", "5x+1", "mod16_ballot_rand", "ballot2_rand"),
                    )
                )
                return (ch, {"separations": seps, "last_l_snapshot": snap_last})

            return (label, {"p": p_i, "k": k_i, "channels": dict(map(_eval_chan, channels))})

        by_pk = dict(map(_eval_pk, _P3_MODULI_PK))
        n_sep = sum(
            map(
                lambda pk_d: sum(
                    map(
                        lambda ch_d: sum(map(lambda s: int(bool(s["separated"])), ch_d["separations"].values())),  # type: ignore[union-attr]
                        pk_d["channels"].values(),  # type: ignore[union-attr]
                    )
                ),
                by_pk.values(),
            )
        )
        return {
            "min_l": cfg.min_l,
            "max_l": cfg.max_l,
            "late_ls": list(late_ls),
            "n_separated": n_sep,
            "survived": n_sep > 0,
            "by_modulus": by_pk,
        }


class ChevalleyStickelbergerAnalyzer(BaseRoundTriageAnalyzer):
    """Unified Round 11 analyser for Chevalley-Warning, Ax-Katz, and Stickelberger triage."""

    domain_name: str = "chevalley_stickelberger_analysis"

    def _default_config(self) -> ChevalleyStickelbergerConfig:
        return ChevalleyStickelbergerConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        return self.run(config)  # type: ignore[arg-type]

    def run(self, cfg: Optional[ChevalleyStickelbergerConfig] = None) -> Dict[str, object]:
        eff = cfg if cfg is not None else ChevalleyStickelbergerConfig()
        sym = ChevalleyStickelbergerSymbolicEngine.run()
        slices = (
            _build_cone_slice_cache(eff.max_b, eff.min_pos_surv, eff.seed)
            if eff.mode in ("ax-katz-cone", "stickelberger-cone", "all")
            else ()
        )
        p1 = AxKatzCarryConeEngine.run(eff, slices) if eff.mode in ("ax-katz-cone", "all") else None
        p2 = StickelbergerConeEngine.run(eff, slices) if eff.mode in ("stickelberger-cone", "all") else None
        p3 = StrictBallotResiduePadicEngine.run(eff) if eff.mode in ("ballot-residue", "all") else None
        survived = sum(
            map(lambda p: int(p is not None and bool(p["survived"])), (p1, p2, p3))
        )
        ak_v = int(p1["ak_bound_viols"]) if p1 is not None else 0
        exact_viols = int(sym["exact_viols"]) + ak_v
        verdict = "KILLED_FULL_FOIL_MATRIX" if survived == 0 else "CANDIDATE_SURVIVED_AUDIT_REQUIRED"
        return {
            "domain": self.domain_name,
            "mode": eff.mode,
            "max_b": eff.max_b,
            "min_l": eff.min_l,
            "max_l": eff.max_l,
            "verdict": verdict,
            "survived_pillars": survived,
            "exact_viols": exact_viols,
            "ak_bound_viols": ak_v,
            "k1_ak_viols": int(sym["k1_ak_viols"]),
            "k2_wrap_compl_viols": int(sym["k2_wrap_compl_viols"]),
            "k3_stick_viols": int(sym["k3_stick_viols"]),
            "k4_refl_viols": int(sym["k4_refl_viols"]),
            "k5_odd_c_viols": int(sym["k5_odd_c_viols"]),
            "k6_nonbool_viols": int(sym["k6_nonbool_viols"]),
            "positive_controls_ok": bool(sym["positive_controls_ok"]),
            "foil2_separated": bool(sym["foil2_separated"]),
            "collatz_conjecture_closed": False,
            "symbolic": sym,
            "pillar1_ax_katz_cone": p1,
            "pillar2_stickelberger_cone": p2,
            "pillar3_ballot_residue": p3,
        }


# APAF Bioinformatics | chevalley_stickelberger_analysis.py | Approved | 2026-12-22
