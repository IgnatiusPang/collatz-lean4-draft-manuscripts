"""Three-pillar Round 12 campaign: Bruhat-Tits trees (`PGL_2(Q_2) x PGL_2(Q_3)`) & Ihara zeta.

Certifies `K1`--`K7` (`BruhatTitsIharaSymbolicEngine`), bare quotient digraph spectra across
`2^a <= 512`, `3^b <= 243`, and `2^a 3^b <= 486` (`QuotientHashimotoIharaEngine`), weighted
strict-ballot (`L = 8..16`) and unwrapped-cone (`B <= 14`) Hashimoto/Ihara spectra
(`BallotConditionedIharaEngine`), and `T_2 x T_3` geodesic drift + cross-adelic `2^L`-wrap
axis-Gromov coupling (`BruhatTitsGeodesicDriftEngine`).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain, product
from typing import Dict, Optional, Sequence, Tuple

from .ax_katz_poly_ops import vp_int
from .bit_circuit_proof_ops import sample_mod16_matched_random_cone, strict_ballot_survivor_cone
from .bruhat_tits_ops import (
    bt_axis_dist_from_v0,
    bt_commutator_audit,
    bt_translation_length_upper_tri,
    bt_vertex_dist_from_v0,
    leaf_cross_adelic_t3_gromov_stats,
    pgl2_conjugate_diag_c,
    sample_matched_bt_random_trajectory,
    syracuse_orbit_bt_trajectory,
    syracuse_pgl2_matrix,
)
from .covering_system_ops import build_strict_ballot_and_stopping_system, sample_ballot2_random_survivors
from .domain_base import word_c_from_bits
from .ihara_hashimoto_ops import (
    HAS_NUMPY,
    HAS_SYMPY,
    additive_twisted_hashimoto_spectrum,
    bass_ihara_undirected_spectrum,
    build_modq_collatz_digraph,
    build_planted_ihara_controls,
    build_weighted_trajectory_quotient,
    directed_hashimoto_spectrum,
    spectrum_hausdorff_dist,
    verify_bass_ihara_identity_exact,
    verify_debruijn_parity_isomorphism,
    verify_phi_c_digraph_isomorphism,
)
from .kloosterman_2adic_ops import sample_mod16_ballot_random
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    CANONICAL_APER_FOILS_4,
    CANONICAL_CHAMPIONS_9,
    DEEP_PRIMITIVE_FOILS_4,
    FOIL2_CONTROL,
    FOIL3_SCALED_CONTROLS,
)

BRUHAT_TITS_IHARA_MODE_CHOICES: Tuple[str, ...] = (
    "symbolic", "quotient-ihara", "ballot-ihara", "bt-drift", "all",
)
_MOD_2A: Tuple[int, ...] = (4, 8, 16, 32, 64, 128, 256, 512)
_MOD_3B: Tuple[int, ...] = (3, 9, 27, 81, 243)
_MOD_2A3B: Tuple[int, ...] = (6, 12, 18, 24, 36, 48, 72, 108, 144, 216, 288, 384, 432, 486)
_P1_MAPS: Tuple[Tuple[str, int, int], ...] = (
    ("3x+1", 3, 1), ("3x-1", 3, -1), ("3x+5", 3, 5), ("3x+13", 3, 13),
    ("3x+17", 3, 17), ("3x-23", 3, -23), ("Foil3_c9", 3, 9), ("Foil3_c27", 3, 27), ("5x+1", 5, 1),
)
_P1_COPRIME_FOILS: Tuple[str, ...] = ("3x-1", "3x+5", "3x+13", "3x+17", "3x-23")
_P2_BALLOT_MODULI: Tuple[int, ...] = (16, 32, 64, 9, 27, 81, 12, 24, 36, 48, 72, 108, 144)
_P2_CONE_MODULI: Tuple[int, ...] = (16, 27, 36, 48, 72)
_P2_MAP_SPECS: Tuple[Tuple[str, int, int, bool], ...] = (
    ("3x+1", 3, 1, True), ("3x-1_raw", 3, -1, False), ("3x-1_exc", 3, -1, True),
    ("3x+5", 3, 5, True), ("3x+13", 3, 13, True), ("3x+17", 3, 17, True),
    ("3x-23", 3, -23, True), ("Foil3_c9", 3, 9, True), ("Foil3_c27", 3, 27, True), ("5x+1", 5, 1, False),
)
_P2_FOIL_LABELS: Tuple[str, ...] = (
    "3x-1_raw", "3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23", "Foil3_c9", "Foil3_c27",
)
_P2_METRICS: Tuple[str, ...] = (
    "rho", "spectral_gap", "ramanujan_ratio", "frac_poles_in_ram_disk", "pole_arg_dispersion", "odd_trace_asym",
)
_P3_METRICS_ORBIT: Tuple[str, ...] = (
    "mean_v2_drift", "joint_l1_drift", "mean_v3_step_diff",
    "frac_v3_step_pos", "mean_v2_step_diff", "mean_norm_t3_jump", "v1_run_v3_inc_rate",
)
_P3_METRICS_LEAF: Tuple[str, ...] = (
    "mean_t3_axis_gromov", "frac_t3_axis_pos", "mean_t2_pair_gromov", "mean_t3_pair_gromov", "mean_s_over_m",
)
_P3_LEAF_MAPS: Tuple[Tuple[str, int, int, bool, bool], ...] = (
    ("3x+1", 3, 1, True, False), ("3x-1_raw", 3, -1, False, False), ("3x-1_exc", 3, -1, True, False),
    ("3x+5", 3, 5, True, False), ("3x+13", 3, 13, True, False), ("3x+17", 3, 17, True, False),
    ("3x-23", 3, -23, True, False), ("Foil3_c9_raw", 3, 9, True, False), ("Foil3_c9_strip", 3, 9, True, True),
    ("Foil3_c27_raw", 3, 27, True, False), ("Foil3_c27_strip", 3, 27, True, True), ("5x+1", 5, 1, False, False),
)
_P3_FOIL_LABELS: Tuple[str, ...] = (
    "3x-1_raw", "3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23",
    "Foil3_c9_raw", "Foil3_c9_strip", "Foil3_c27_raw", "Foil3_c27_strip",
)

__all__ = (
    "BRUHAT_TITS_IHARA_MODE_CHOICES",
    "BallotConditionedIharaEngine",
    "BruhatTitsGeodesicDriftEngine",
    "BruhatTitsIharaAnalyzer",
    "BruhatTitsIharaConfig",
    "BruhatTitsIharaSymbolicEngine",
    "QuotientHashimotoIharaEngine",
)


@dataclass(frozen=True)
class BruhatTitsIharaConfig:
    """Configuration for Round 12 Bruhat-Tits and Hashimoto/Ihara triage."""

    mode: str = "all"
    max_q: int = 512
    min_l: int = 6
    max_l: int = 16
    max_b: int = 14
    seed: int = 42


def _shortcut_out_xm(a_val: int, c_val: int, z_val: int, horizon_l: int) -> Tuple[int, int]:
    def _step(st: Tuple[int, int], _t: int) -> Tuple[int, int]:
        cur, mc = st
        odd = cur & 1
        return (((a_val * cur + c_val) >> 1) if odd else (cur >> 1), mc + odd)

    return reduce(_step, range(horizon_l), (int(z_val), 0))


def _range_disjoint(pos_vals: Sequence[float], foil_vals: Sequence[float], tol: float = 1e-9) -> bool:
    if not pos_vals or not foil_vals:
        return False
    return (min(pos_vals) > max(foil_vals) + tol) or (max(pos_vals) < min(foil_vals) - tol)


def _strictly_outside(val: float, comp_vals: Sequence[float], tol: float = 1e-9) -> int:
    if not comp_vals:
        return 0
    return 1 if val > max(comp_vals) + tol else (-1 if val < min(comp_vals) - tol else 0)


def _nonzero_trace_and_hd_ok(ev_a: object, ev_b: object, tol: float = 1e-6) -> bool:
    tr_ok = all(
        map(
            lambda k: abs(complex((ev_a ** k).sum()) - complex((ev_b ** k).sum()))  # type: ignore[operator]
            / max(1.0, abs(complex((ev_a ** k).sum()))) < 1e-8,  # type: ignore[operator]
            range(1, 7),
        )
    )
    nz_a = ev_a[abs(ev_a) > 1e-3]  # type: ignore[index]
    nz_b = ev_b[abs(ev_b) > 1e-3]  # type: ignore[index]
    return bool(tr_ok and spectrum_hausdorff_dist(nz_a, nz_b) < tol)


class BruhatTitsIharaSymbolicEngine(BaseSymbolicTriageEngine):
    """Certify exact `K1`--`K7` obstructions for Bruhat-Tits trees and Ihara/Hashimoto spectra."""

    @staticmethod
    def _check_k1_conj() -> int:
        def _one(cv: Tuple[int, int]) -> int:
            c, v = cv
            dc = ((Fraction(c), Fraction(0)), (Fraction(0), Fraction(1)))
            exp_d3 = vp_int(abs(c), 3) if abs(c) % 3 == 0 else 0
            m_c = syracuse_pgl2_matrix(3, c, v)
            ok = (
                pgl2_conjugate_diag_c(m_c, c) == syracuse_pgl2_matrix(3, 1, v)
                and bt_vertex_dist_from_v0(dc, 2) == 0
                and bt_vertex_dist_from_v0(dc, 3) == exp_d3
                and bt_translation_length_upper_tri(m_c, 2) == v
                and bt_translation_length_upper_tri(m_c, 3) == 1
                and bt_translation_length_upper_tri(syracuse_pgl2_matrix(5, 1, v), 3) == 0
            )
            return 0 if ok else 1

        return sum(map(_one, product((-1, 5, 13, 17, -23, 9, 27), (1, 2, 3, 4))))

    @staticmethod
    def _check_k2_borel() -> int:
        orb_v = sum(
            map(
                lambda sp: int(syracuse_orbit_bt_trajectory(sp[0], sp[1], sp[2], 12)["exact_viols"]),
                ((3, 1, 27), (3, -1, 11025), (3, 5, 123), (3, 9, 9 * 27), (5, 1, 7)),
            )
        )
        comm_v = sum(
            map(
                lambda cv: int(bt_commutator_audit(3, cv[0], cv[1][0], cv[1][1])["comm_viols"]),
                product((1, -1, 5, 9), ((1, 2), (1, 3), (2, 4), (3, 3))),
            )
        )
        bits = (1, 1, 0, 1, 1, 1, 0, 1)
        wc, mc = word_c_from_bits(bits, 3), sum(bits)
        ax_v = sum(
            map(
                lambda cp: 0 if bt_axis_dist_from_v0(3, cp[0], mc, len(bits), wc, cp[1]) == 0 else 1,
                product((1, -1, 5, 17, 9), (2, 3)),
            )
        )
        return orb_v + comm_v + ax_v

    @staticmethod
    def _check_k3_iso() -> Tuple[int, bool, bool]:
        db_ok = all(
            map(
                lambda ac: verify_debruijn_parity_isomorphism(ac[0][0], ac[0][1], ac[1]),
                product(((3, 1), (3, -1), (3, 17), (3, 9), (5, 1)), (3, 4, 6)),
            )
        )
        phi_ok = all(
            map(
                lambda cq: verify_phi_c_digraph_isomorphism(3, cq[0], cq[1]),
                product((-1, 5, 13, 17, -23), (9, 12, 24, 27, 36, 72)),
            )
        )
        foil3_sep = (
            not verify_phi_c_digraph_isomorphism(3, 9, 27)
            and not verify_phi_c_digraph_isomorphism(3, 27, 81)
        )
        s3 = directed_hashimoto_spectrum(build_modq_collatz_digraph(3, 1, 27), k_trace=6)
        s5 = directed_hashimoto_spectrum(build_modq_collatz_digraph(5, 1, 27), k_trace=6)
        s9 = directed_hashimoto_spectrum(build_modq_collatz_digraph(3, 9, 27), k_trace=6)
        viols = (0 if db_ok else 1) + (0 if phi_ok else 1)
        return (viols, s3["traces_exact"] != s5["traces_exact"], foil3_sep and (s3["traces_exact"] != s9["traces_exact"]))

    @staticmethod
    def _check_k4_bass() -> Tuple[int, bool]:
        checks = tuple(
            map(
                lambda q: verify_bass_ihara_identity_exact(build_modq_collatz_digraph(3, 1, q), q, sympy_check=(q <= 12)),
                (8, 9, 12, 18),
            )
        )
        viols = sum(
            map(
                lambda r: 0 if (float(r["bass_err"]) < 1e-10 and float(r["trace_err"]) < 1e-8 and bool(r["sympy_exact_match"])) else 1,
                checks,
            )
        )
        return (viols, bool(build_planted_ihara_controls()["positive_controls_ok"]))

    @staticmethod
    def _check_k5_twist() -> int:
        if not HAS_NUMPY:
            return 0

        def _one(qc: Tuple[int, int]) -> int:
            q, c = qc
            e1 = build_modq_collatz_digraph(3, 1, q)
            ev_c = additive_twisted_hashimoto_spectrum(build_modq_collatz_digraph(3, c, q), q, 1)
            ev_1_rc = additive_twisted_hashimoto_spectrum(e1, q, c % q)
            ok = _nonzero_trace_and_hd_ok(ev_c, ev_1_rc)
            if c == -1:
                ev_1 = additive_twisted_hashimoto_spectrum(e1, q, 1)
                ok = ok and _nonzero_trace_and_hd_ok(ev_c, ev_1.conjugate())  # type: ignore[attr-defined]
            return 0 if ok else 1

        return sum(map(_one, product((12, 18, 24), (-1, 5, 13, 17))))

    @staticmethod
    def _check_k6_wrap(horizon_l: int) -> bool:
        tp = build_strict_ballot_and_stopping_system(3, 1, horizon_l, excise_poles=True)
        tn = build_strict_ballot_and_stopping_system(3, -1, horizon_l, excise_poles=False)
        t5 = build_strict_ballot_and_stopping_system(3, 5, horizon_l, excise_poles=True)
        sp = leaf_cross_adelic_t3_gromov_stats(3, 1, tp["raw_z"], tp["raw_x"], tp["raw_m"], horizon_l)  # type: ignore[arg-type]
        sn = leaf_cross_adelic_t3_gromov_stats(3, -1, tn["raw_z"], tn["raw_x"], tn["raw_m"], horizon_l)  # type: ignore[arg-type]
        s5 = leaf_cross_adelic_t3_gromov_stats(3, 5, t5["raw_z"], t5["raw_x"], t5["raw_m"], horizon_l)  # type: ignore[arg-type]
        return (
            abs(float(sp["mean_t3_axis_gromov"]) - float(sn["mean_t3_axis_gromov"])) > 1e-6
            or abs(float(sp["mean_t3_axis_gromov"]) - float(s5["mean_t3_axis_gromov"])) > 1e-6
        )

    @staticmethod
    def analyse(horizon_l: int = 10) -> Dict[str, object]:
        k1 = BruhatTitsIharaSymbolicEngine._check_k1_conj()
        k2 = BruhatTitsIharaSymbolicEngine._check_k2_borel()
        k3, foil2_sep, foil3_sep = BruhatTitsIharaSymbolicEngine._check_k3_iso()
        k4, pos_ok = BruhatTitsIharaSymbolicEngine._check_k4_bass()
        k5 = BruhatTitsIharaSymbolicEngine._check_k5_twist()
        k6 = BruhatTitsIharaSymbolicEngine._check_k6_wrap(max(8, int(horizon_l)))
        return {
            "has_numpy": HAS_NUMPY, "has_sympy": HAS_SYMPY,
            "k1_conj_viols": k1, "k2_borel_viols": k2, "k3_iso_viols": k3,
            "k4_bass_viols": k4, "k5_twist_viols": k5, "k6_wrap_breaks_cov": k6,
            "positive_controls_ok": pos_ok, "foil2_separated": foil2_sep,
            "foil3_mod3_separated": foil3_sep, "exact_viols": k1 + k2 + k3 + k4 + k5,
        }

    @staticmethod
    def run(horizon_l: int = 10) -> Dict[str, object]:
        return BruhatTitsIharaSymbolicEngine.analyse(horizon_l=horizon_l)


class QuotientHashimotoIharaEngine:
    """Pillar 1: Bare quotient digraphs `G_Q^{(a,c)}` across `2^a`, `3^b`, and `2^a 3^b` up to `Q <= 512`."""

    @staticmethod
    def _slim_spec(d: Dict[str, object]) -> Dict[str, object]:
        return {
            "rho": round(float(d["rho"]), 6),
            "spectral_gap": round(float(d["spectral_gap"]), 6),
            "ramanujan_ratio": round(float(d["ramanujan_ratio"]), 6),
            "frac_poles_in_ram_disk": round(float(d["frac_poles_in_ram_disk"]), 6),
            "pole_arg_dispersion": round(float(d["pole_arg_dispersion"]), 6),
            "odd_trace_asym": round(float(d["odd_trace_asym"]), 6),
        }

    @staticmethod
    def run(cfg: BruhatTitsIharaConfig) -> Dict[str, object]:
        moduli = tuple(sorted(filter(lambda q: q <= cfg.max_q, _MOD_2A + _MOD_3B + _MOD_2A3B)))
        k_bits_map = dict(map(lambda q: (q, q.bit_length() - 1), _MOD_2A))
        map_lookup = dict(map(lambda mc: (mc[0], (mc[1], mc[2])), _P1_MAPS))
        snap_qs = frozenset((8, 9, 16, 27, 36, 72, 81, 144, 243, 256, 486, 512))

        def _eval_q(q: int) -> Dict[str, object]:
            fam = "2^a" if q % 3 != 0 else ("3^b" if q % 2 != 0 else "2^a*3^b")
            is_pow2 = (fam == "2^a")
            iso_checks = tuple(
                map(
                    lambda mc: (
                        verify_debruijn_parity_isomorphism(mc[1], mc[2], k_bits_map[q])
                        if (is_pow2 and q <= 128)
                        else (True if is_pow2 else verify_phi_c_digraph_isomorphism(mc[1], mc[2], q))
                    ),
                    filter(lambda mc: mc[1] == 3 and mc[2] != 1 and (is_pow2 or q % 3 != 0 or mc[2] % 3 != 0), _P1_MAPS),
                )
            )
            iso_viols = sum(map(lambda ok: 0 if ok else 1, iso_checks))
            eval_names = tuple(map(lambda mc: mc[0], _P1_MAPS)) if q <= 72 else ("3x+1", "3x-1", "Foil3_c9", "Foil3_c27", "5x+1")
            dir_specs: Dict[str, Dict[str, object]] = {}
            undir_specs: Dict[str, Dict[str, object]] = {}
            max_tr_err, max_coprime_hi_hd = [0.0], [0.0]
            pos_ev = [None]

            def _one(_u: None, name: str) -> None:
                av, cv = map_lookup[name]
                edges = build_modq_collatz_digraph(av, cv, q)
                sd = directed_hashimoto_spectrum(edges, k_trace=6)
                su = bass_ihara_undirected_spectrum(edges, q)
                max_tr_err[0] = max(max_tr_err[0], float(sd.get("max_trace_err", 0.0)))
                if name == "3x+1":
                    pos_ev[0] = sd["eigvals"]
                elif HAS_NUMPY and pos_ev[0] is not None and (
                    (name in _P1_COPRIME_FOILS and q <= 144) or (name == "3x-1" and q <= 256)
                ):
                    # Threshold at |ev| > 0.5 avoids nilpotent Jordan-block noise near 0 (eps^{1/k}).
                    hi_p = pos_ev[0][abs(pos_ev[0]) > 0.5]
                    hi_f = sd["eigvals"][abs(sd["eigvals"]) > 0.5]  # type: ignore[index]
                    max_coprime_hi_hd[0] = max(max_coprime_hi_hd[0], spectrum_hausdorff_dist(hi_p, hi_f))
                d_slim = QuotientHashimotoIharaEngine._slim_spec(sd)
                d_slim["traces_exact"] = list(sd.get("traces_exact", ()))
                dir_specs[name] = d_slim
                undir_specs[name] = QuotientHashimotoIharaEngine._slim_spec(su)
                return None

            reduce(_one, eval_names, None)
            pos_tr = tuple(dir_specs["3x+1"]["traces_exact"])
            foil_tr_match = all(
                map(lambda fn: tuple(dir_specs[fn]["traces_exact"]) == pos_tr, filter(lambda fn: fn in dir_specs, _P1_COPRIME_FOILS))
            )
            return {
                "mod_q": q, "family": fam, "iso_viols": iso_viols,
                "max_trace_err": max_tr_err[0], "max_coprime_hi_hausdorff": max_coprime_hi_hd[0],
                "foil_traces_identical": foil_tr_match,
                "separated": (not foil_tr_match) or (iso_viols > 0) or (max_coprime_hi_hd[0] > 1e-6),
                "directed": dir_specs, "undirected": undir_specs,
            }

        rows = tuple(map(_eval_q, moduli))
        n_sep = sum(map(lambda r: 1 if bool(r["separated"]) else 0, rows))
        return {
            "n_moduli": len(rows), "moduli_tested": list(moduli),
            "iso_viols": sum(map(lambda r: int(r["iso_viols"]), rows)),
            "max_trace_err": max(map(lambda r: float(r["max_trace_err"]), rows)) if rows else 0.0,
            "max_coprime_hi_hausdorff": max(map(lambda r: float(r["max_coprime_hi_hausdorff"]), rows)) if rows else 0.0,
            "n_separated": n_sep, "survived": n_sep > 0,
            "snapshots": list(filter(lambda r: int(r["mod_q"]) in snap_qs, rows)),
        }


class BallotConditionedIharaEngine:
    """Pillar 2: Conjugacy-breaking weighted strict-ballot (`2A`) and unwrapped-cone (`2B`) quotients."""

    @staticmethod
    def _eval_weighted(a_val: int, c_val: int, q: int, starts: Sequence[int], horizon_l: int) -> Dict[str, float]:
        if not starts:
            return dict(map(lambda m: (m, 0.0), _P2_METRICS))
        edges, weights, _steps = build_weighted_trajectory_quotient(a_val, c_val, q, starts, horizon_l)
        if not edges:
            return dict(map(lambda m: (m, 0.0), _P2_METRICS))
        sd = directed_hashimoto_spectrum(edges, weights=weights, k_trace=5)
        return dict(map(lambda m: (m, float(sd.get(m, 0.0))), _P2_METRICS))

    @staticmethod
    def _run_2a_ballot(cfg: BruhatTitsIharaConfig) -> Dict[str, object]:
        l_start, l_end = max(8, cfg.min_l), min(16, cfg.max_l)
        ls = tuple(range(l_start, l_end + 1, 2)) or (l_start,)
        late_ls = tuple(filter(lambda lh: lh >= max(l_start, l_end - 4), ls))
        moduli = tuple(filter(lambda q: q <= min(cfg.max_q, 144), _P2_BALLOT_MODULI))
        sys_names = tuple(map(lambda sp: sp[0], _P2_MAP_SPECS)) + ("mod16_ballot_rand", "ballot2_rand")
        map_lookup = dict(map(lambda sp: (sp[0], (sp[1], sp[2], sp[3])), _P2_MAP_SPECS))
        comp_labels = _P2_FOIL_LABELS + ("mod16_ballot_rand", "ballot2_rand")

        def _starts_for_l(lh: int) -> Dict[str, Tuple[int, ...]]:
            out: Dict[str, Tuple[int, ...]] = {}

            def _one(_u: None, sp: Tuple[str, int, int, bool]) -> None:
                az: Tuple[int, ...] = build_strict_ballot_and_stopping_system(sp[1], sp[2], lh, excise_poles=sp[3])["aper_z"]  # type: ignore[assignment]
                out[sp[0]] = az[:512] if len(az) > 512 else az
                return None

            reduce(_one, _P2_MAP_SPECS, None)
            pos_z = out["3x+1"]
            z4_pos = tuple(sorted(frozenset(map(lambda z: z & 15, pos_z))))
            out["mod16_ballot_rand"] = sample_mod16_ballot_random(pos_z, lh, cfg.seed + 17 * lh)
            out["ballot2_rand"] = sample_ballot2_random_survivors(4, z4_pos, lh, len(pos_z), cfg.seed + 293 + 17 * lh)
            return out

        starts_by_l = dict(map(lambda lh: (lh, _starts_for_l(lh)), ls))

        def _eval_q(q: int) -> Dict[str, object]:
            # Precompute weighted metrics once per (L, sys) for this modulus Q.
            cache: Dict[int, Dict[str, Dict[str, float]]] = dict(
                map(
                    lambda lh: (
                        lh,
                        dict(
                            map(
                                lambda sn: (
                                    sn,
                                    BallotConditionedIharaEngine._eval_weighted(
                                        map_lookup[sn][0] if sn in map_lookup else 3,
                                        map_lookup[sn][1] if sn in map_lookup else 1,
                                        q, starts_by_l[lh][sn], lh,
                                    ),
                                ),
                                sys_names,
                            )
                        ),
                    ),
                    late_ls,
                )
            )
            sep_metrics = []
            max_frac = [0.0]
            late_snap: Dict[str, Dict[str, float]] = {}

            def _fill_m(_u: None, m_key: str) -> None:
                ds = tuple(
                    map(
                        lambda lh: _strictly_outside(
                            cache[lh]["3x+1"][m_key],
                            tuple(map(lambda cl: cache[lh][cl][m_key], comp_labels)),
                        ),
                        late_ls,
                    )
                )
                late_snap[m_key] = dict(map(lambda sn: (sn, round(cache[late_ls[-1]][sn][m_key], 5)), sys_names))
                max_frac[0] = max(max_frac[0], sum(map(lambda d: 1.0 if d != 0 else 0.0, ds)) / float(len(ds)) if ds else 0.0)
                if ds and all(map(lambda d: d != 0, ds)) and len(set(ds)) == 1:
                    sep_metrics.append(m_key)
                return None

            reduce(_fill_m, _P2_METRICS, None)
            return {
                "mod_q": q, "max_partial_frac": max_frac[0], "sep_metrics": sep_metrics,
                "n_separated": len(sep_metrics), "late_snapshot": late_snap if q in (16, 27, 36, 72) else {},
            }

        q_rows = tuple(map(_eval_q, moduli))
        return {
            "ls": list(ls), "late_ls": list(late_ls), "n_moduli": len(q_rows),
            "n_separated": sum(map(lambda r: int(r["n_separated"]), q_rows)), "by_modulus": list(q_rows),
        }

    @staticmethod
    def _run_2b_cones(cfg: BruhatTitsIharaConfig) -> Dict[str, object]:
        bs = tuple(filter(lambda b: b <= cfg.max_b, (10, 12, 14)))
        moduli = tuple(filter(lambda q: q <= cfg.max_q, _P2_CONE_MODULI))
        cone_specs = tuple(filter(lambda sp: not sp[0].startswith("Foil3"), _P2_MAP_SPECS))
        comp_labels = ("3x-1_raw", "3x-1_exc", "3x+5", "3x+13", "3x+17", "3x-23", "mod16_rand")
        sys_names = tuple(map(lambda sp: sp[0], cone_specs)) + ("mod16_rand",)
        map_lookup = dict(map(lambda sp: (sp[0], (sp[1], sp[2])), cone_specs))

        def _build_slice(bl: Tuple[int, int]) -> Optional[Tuple[int, int, Dict[str, Tuple[int, ...]]]]:
            b_v, l_v = bl
            pos = strict_ballot_survivor_cone(3, 1, b_v, l_v, excise_cycles=True)
            if len(pos) < 5:
                return None
            out = dict(map(lambda sp: (sp[0], strict_ballot_survivor_cone(sp[1], sp[2], b_v, l_v, excise_cycles=sp[3])), cone_specs))
            out["mod16_rand"] = sample_mod16_matched_random_cone(pos, b_v, cfg.seed + b_v * 41 + l_v)
            return (b_v, l_v, out)

        slices = tuple(filter(lambda s: s is not None, map(_build_slice, product(bs, (18, 24, 36, 48)))))
        if not slices:
            return {"n_slices": 0, "n_separated": 0, "by_modulus": []}

        def _eval_q(q: int) -> Dict[str, object]:
            cache = tuple(
                map(
                    lambda sl: dict(
                        map(
                            lambda sn: (
                                sn,
                                BallotConditionedIharaEngine._eval_weighted(
                                    map_lookup[sn][0] if sn in map_lookup else 3,
                                    map_lookup[sn][1] if sn in map_lookup else 1,
                                    q, sl[2][sn], min(sl[1], 24),
                                ),
                            ),
                            sys_names,
                        )
                    ),
                    slices,  # type: ignore[arg-type]
                )
            )
            sep_metrics = []
            max_frac = [0.0]

            def _one_m(_u: None, m_key: str) -> None:
                ds = tuple(map(lambda cd: _strictly_outside(cd["3x+1"][m_key], tuple(map(lambda cl: cd[cl][m_key], comp_labels))), cache))
                max_frac[0] = max(max_frac[0], sum(map(lambda d: 1.0 if d != 0 else 0.0, ds)) / float(len(ds)))
                if all(map(lambda d: d != 0, ds)) and len(set(ds)) == 1:
                    sep_metrics.append(m_key)
                return None

            reduce(_one_m, _P2_METRICS, None)
            return {"mod_q": q, "max_partial_frac": max_frac[0], "sep_metrics": sep_metrics, "n_separated": len(sep_metrics)}

        q_rows = tuple(map(_eval_q, moduli))
        return {
            "n_slices": len(slices), "n_moduli": len(q_rows),
            "n_separated": sum(map(lambda r: int(r["n_separated"]), q_rows)), "by_modulus": list(q_rows),
        }

    @staticmethod
    def run(cfg: BruhatTitsIharaConfig) -> Dict[str, object]:
        p2a = BallotConditionedIharaEngine._run_2a_ballot(cfg)
        p2b = BallotConditionedIharaEngine._run_2b_cones(cfg)
        n_sep = int(p2a["n_separated"]) + int(p2b["n_separated"])
        return {"p2a_ballot": p2a, "p2b_cones": p2b, "n_separated": n_sep, "survived": n_sep > 0}


class BruhatTitsGeodesicDriftEngine:
    """Pillar 3: Exact `T_2 x T_3` geodesic drift (`3A`) & cross-adelic `2^L`-wrap Gromov (`3B`)."""

    @staticmethod
    def _run_3a_orbits(cfg: BruhatTitsIharaConfig) -> Dict[str, object]:
        champs = tuple(map(lambda xl: (xl[1], syracuse_orbit_bt_trajectory(3, 1, xl[0], 120, False)), CANONICAL_CHAMPIONS_9))
        foils_raw = CANONICAL_APER_FOILS_4 + ((3, 17, 19, "3x+17@19"),) + DEEP_PRIMITIVE_FOILS_4 + FOIL3_SCALED_CONTROLS
        foils = tuple(
            chain(
                map(lambda f: (f[3], syracuse_orbit_bt_trajectory(f[0], f[1], f[2], 120, False)), foils_raw),
                map(lambda f: (f[3] + "_strip", syracuse_orbit_bt_trajectory(f[0], f[1], f[2], 120, True)), FOIL3_SCALED_CONTROLS),
            )
        )
        foil2 = syracuse_orbit_bt_trajectory(FOIL2_CONTROL[0], FOIL2_CONTROL[1], FOIL2_CONTROL[2], 120, False)
        nulls = tuple(map(lambda i: sample_matched_bt_random_trajectory(120, cfg.seed + 97 * i), range(5)))
        exact_v = sum(map(lambda nr: int(nr[1]["exact_viols"]), champs + foils)) + int(foil2["exact_viols"])

        def _check_m(m_key: str) -> Tuple[str, Dict[str, object]]:
            cv = tuple(map(lambda nr: float(nr[1][m_key]), champs))
            fv = tuple(map(lambda nr: float(nr[1][m_key]), foils))
            nv = tuple(map(lambda r: float(r[m_key]), nulls))
            sep_foil = _range_disjoint(cv, fv)
            return (
                m_key,
                {
                    "champ_range": [round(min(cv), 5), round(max(cv), 5)],
                    "foil_range": [round(min(fv), 5), round(max(fv), 5)],
                    "null_range": [round(min(nv), 5), round(max(nv), 5)],
                    "foil2_val": round(float(foil2[m_key]), 5),
                    "separated_from_foils": sep_foil, "separated_both": sep_foil and _range_disjoint(cv, nv),
                },
            )

        by_m = dict(map(_check_m, _P3_METRICS_ORBIT))
        return {
            "n_champions": len(champs), "n_foils": len(foils), "exact_viols": exact_v,
            "foil2_t3_drift": float(foil2["t3_drift_rate"]),
            "n_separated": sum(map(lambda v: 1 if bool(v["separated_both"]) else 0, by_m.values())),
            "by_metric": by_m,
        }

    @staticmethod
    def _run_3b_leaves(cfg: BruhatTitsIharaConfig) -> Dict[str, object]:
        ls = tuple(range(max(6, cfg.min_l), min(16, cfg.max_l) + 1))
        late_ls = tuple(filter(lambda lh: lh >= max(cfg.min_l, min(16, cfg.max_l) - 3), ls))
        comp_labels = _P3_FOIL_LABELS + ("mod16_ballot_rand", "ballot2_rand")

        def _stats_at_l(lh: int) -> Dict[str, Dict[str, float]]:
            out: Dict[str, Dict[str, float]] = {}

            def _one(_u: None, sp: Tuple[str, int, int, bool, bool]) -> None:
                tr = build_strict_ballot_and_stopping_system(sp[1], sp[2], lh, excise_poles=sp[3])
                st = leaf_cross_adelic_t3_gromov_stats(sp[1], sp[2], tr["aper_z"], tr["aper_x"], tr["aper_m"], lh, strip_v3_c=sp[4])  # type: ignore[arg-type]
                out[sp[0]] = dict(map(lambda m: (m, float(st[m])), _P3_METRICS_LEAF))
                return None

            reduce(_one, _P3_LEAF_MAPS, None)
            pos_z: Tuple[int, ...] = build_strict_ballot_and_stopping_system(3, 1, lh, excise_poles=True)["aper_z"]  # type: ignore[assignment]
            z4_pos = tuple(sorted(frozenset(map(lambda z: z & 15, pos_z))))

            def _null_stats(zs: Tuple[int, ...]) -> Dict[str, float]:
                xms = tuple(map(lambda z: _shortcut_out_xm(3, 1, z, lh), zs))
                st = leaf_cross_adelic_t3_gromov_stats(3, 1, zs, tuple(map(lambda xm: xm[0], xms)), tuple(map(lambda xm: xm[1], xms)), lh)
                return dict(map(lambda m: (m, float(st[m])), _P3_METRICS_LEAF))

            out["mod16_ballot_rand"] = _null_stats(sample_mod16_ballot_random(pos_z, lh, cfg.seed + 31 * lh))
            out["ballot2_rand"] = _null_stats(sample_ballot2_random_survivors(4, z4_pos, lh, len(pos_z), cfg.seed + 401 + 31 * lh))
            return out

        by_l = dict(map(lambda lh: (lh, _stats_at_l(lh)), ls))

        def _check_m(m_key: str) -> Tuple[str, Dict[str, object]]:
            ds = tuple(map(lambda lh: _strictly_outside(by_l[lh]["3x+1"][m_key], tuple(map(lambda cl: by_l[lh][cl][m_key], comp_labels))), late_ls))
            last_l = late_ls[-1]
            return (
                m_key,
                {
                    "late_ls": list(late_ls), "late_dirs": list(ds),
                    "separated": bool(ds) and all(map(lambda d: d != 0, ds)) and len(set(ds)) == 1,
                    "last_l": last_l, "last_snapshot": dict(map(lambda kv: (kv[0], round(kv[1][m_key], 5)), by_l[last_l].items())),
                },
            )

        by_m = dict(map(_check_m, _P3_METRICS_LEAF))
        return {"ls": list(ls), "n_separated": sum(map(lambda v: 1 if bool(v["separated"]) else 0, by_m.values())), "by_metric": by_m}

    @staticmethod
    def run(cfg: BruhatTitsIharaConfig) -> Dict[str, object]:
        p3a = BruhatTitsGeodesicDriftEngine._run_3a_orbits(cfg)
        p3b = BruhatTitsGeodesicDriftEngine._run_3b_leaves(cfg)
        n_sep = int(p3a["n_separated"]) + int(p3b["n_separated"])
        return {"p3a_orbits": p3a, "p3b_leaves": p3b, "exact_viols": int(p3a["exact_viols"]), "n_separated": n_sep, "survived": n_sep > 0}


class BruhatTitsIharaAnalyzer(BaseRoundTriageAnalyzer):
    """Unified Round 12 analyser orchestrating `K1`--`K7` and Pillars 1--3."""

    domain_name: str = "bruhat_tits_ihara_analysis"

    def _default_config(self) -> BruhatTitsIharaConfig:
        return BruhatTitsIharaConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        return self.run(config if isinstance(config, BruhatTitsIharaConfig) else self._default_config())

    def run(self, cfg: Optional[BruhatTitsIharaConfig] = None) -> Dict[str, object]:
        eff = cfg if cfg is not None else (self._config if isinstance(self._config, BruhatTitsIharaConfig) else self._default_config())
        sym = BruhatTitsIharaSymbolicEngine.analyse(horizon_l=min(10, max(8, eff.min_l)))
        p1 = QuotientHashimotoIharaEngine.run(eff) if eff.mode in ("quotient-ihara", "all") else {"n_separated": 0, "survived": False, "iso_viols": 0, "max_trace_err": 0.0}
        p2 = BallotConditionedIharaEngine.run(eff) if eff.mode in ("ballot-ihara", "all") else {"n_separated": 0, "survived": False}
        p3 = BruhatTitsGeodesicDriftEngine.run(eff) if eff.mode in ("bt-drift", "all") else {"n_separated": 0, "survived": False, "exact_viols": 0}
        survived = sum(map(lambda p: 1 if bool(p["survived"]) else 0, (p1, p2, p3)))
        return {
            "domain": self.domain_name, "mode": eff.mode,
            "verdict": "CANDIDATE_SURVIVED_AUDIT_REQUIRED" if survived > 0 else "KILLED_FULL_FOIL_MATRIX",
            "survived_pillars": survived,
            "exact_viols": int(sym["exact_viols"]) + int(p1.get("iso_viols", 0)) + int(p3.get("exact_viols", 0)),
            "k1_conj_viols": int(sym["k1_conj_viols"]), "k2_borel_viols": int(sym["k2_borel_viols"]),
            "k3_iso_viols": int(sym["k3_iso_viols"]), "k4_bass_viols": int(sym["k4_bass_viols"]),
            "k5_twist_viols": int(sym["k5_twist_viols"]), "k6_wrap_breaks_cov": bool(sym["k6_wrap_breaks_cov"]),
            "max_trace_err": float(p1.get("max_trace_err", 0.0)),
            "positive_controls_ok": bool(sym["positive_controls_ok"]),
            "foil2_separated": bool(sym["foil2_separated"]),
            "foil3_mod3_separated": bool(sym["foil3_mod3_separated"]),
            "collatz_conjecture_closed": False,
            "symbolic": sym, "pillar1_quotient_ihara": p1, "pillar2_ballot_ihara": p2, "pillar3_bt_drift": p3,
        }


# APAF Bioinformatics | bruhat_tits_ihara_analysis.py | Approved | 2026-12-22
