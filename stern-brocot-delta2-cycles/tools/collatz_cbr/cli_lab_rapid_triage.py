"""Declarative loop-free CLI handlers for `symbolic-triage` and `rapid-triage`."""

from __future__ import annotations

import argparse
from typing import Callable, Dict, Tuple

from .cli_framework import (
    ArgSpec,
    CliCommandRegistry,
    CliOutputEmitter,
    SubcommandSpec,
    format_dict_table as _tbl,
    parse_int_csv,
)
from .wall1_lab.rapid_triage import (
    RAPID_TRIAGE_BATCH_CHOICES,
    RapidTriageAnalyzer,
    RapidTriageConfig,
)
from .wall1_lab.symbolic_triage import (
    SYMBOLIC_TRIAGE_MODE_CHOICES,
    SymbolicTriageAnalyzer,
    SymbolicTriageConfig,
)
from .wall1_lab.tree_code_evolution_engines import (
    TreeCodeEvolutionAnalyzer,
    TreeCodeEvolutionConfig,
)
from .wall1_lab.base6_ca_srs import (
    BASE6_CA_SRS_MODE_CHOICES,
    Base6CaSrsAnalyzer,
    Base6CaSrsConfig,
)
from .wall1_lab.bit_circuit_proof import (
    BIT_CIRCUIT_MODE_CHOICES,
    BitCircuitProofAnalyzer,
    BitCircuitProofConfig,
)
from .wall1_lab.proof_complexity_cuts import (
    PROOF_COMPLEXITY_MODE_CHOICES,
    ProofComplexityCutsAnalyzer,
    ProofComplexityCutsConfig,
)
from .wall1_lab.algebraic_sos_pb_proof import (
    ALGEBRAIC_SOS_PB_MODE_CHOICES,
    AlgebraicSosPbProofAnalyzer,
    AlgebraicSosPbProofConfig,
)
from .wall1_lab.bit_polytope_cutting_planes import (
    BIT_POLYTOPE_CUTS_MODE_CHOICES,
    BitPolytopeCuttingPlanesAnalyzer,
    BitPolytopeCuttingPlanesConfig,
)
from .wall1_lab.sat_proof_anatomy import (
    SAT_ANATOMY_MODE_CHOICES,
    SatProofAnatomyAnalyzer,
    SatProofAnatomyConfig,
)
from .wall1_lab.signed_digit_bt_numeration import (
    SIGNED_DIGIT_MODE_CHOICES,
    SignedDigitBtAnalyzer,
    SignedDigitBtConfig,
)
from .wall1_lab.padic_cf_analysis import (
    PADIC_CF_MODE_CHOICES,
    PadicCFAnalyzer,
    PadicCFConfig,
)
from .wall1_lab.coding_delsarte_analysis import (
    CODING_DELSARTE_MODE_CHOICES,
    CodingDelsarteAnalyzer,
    CodingDelsarteConfig,
)
from .wall1_lab.sliding_window_int_hull import (
    SlidingWindowIntHullAnalyzer,
    SlidingWindowIntHullConfig,
)
from .wall1_lab.unwrapped_poly_and_intgap import (
    MODE_CHOICES as UNWRAPPED_MODE_CHOICES,
    UnwrappedPolyAndIntGapAnalyzer,
    UnwrappedPolyAndIntGapConfig,
)

_EMITTER = CliOutputEmitter()

_SYMBOLIC_PRINTERS: Tuple[Tuple[str, Callable[[Dict[str, object]], str]], ...] = (
    ("cyclotomic_result", lambda d: f"\n[2] Cyclotomic Ray Syzygy (L={d['horizon_l']}, deg={d['degree_m']}, a={d['odd_a']}): rank_Q={d['rank_q']}, nullity_Q={d['nullity_q']}, exc_rank_Q={d['excised_rank_q']}, exc_nullity_Q={d['excised_nullity_q']}, foil1a_sep={d['foil1a_separated']}, refl_viols={d['reflection_viols']}"),
    ("mealy_result", lambda d: f"\n[2b] Affine Mealy Composition (U={d['u_total']}, R={d['r_total']}, c={d['c_val']}): B_W={d['b_word']}, z_min_pos={d['z_min_pos']}, z_min_c={d['z_min_c']}, z3_c={d['z3_c_mod_3u']}, pos_floor_ok={d['positivity_floor_ok']}, viols={d['exact_viols']}"),
    ("two_adic_result", lambda d: f"\n[2c] 2-Adic Mahler / Amice-Iwasawa / van der Put (L={d['horizon_l']}, |+|={d['n_pos_aper']}, |-|={d['n_neg_aper']}): m_inv={d['mahler_inv_viols']}, vdp_inv={d['vdp_inv_viols']}, kr_par={d['kronecker_parity_viols']}, bridge={d['fourier_bridge_max_err']}, refl={d['antipalindromic_raw_viols']}, mu0={d['mu_norm_a0_is_zero']}"),
    ("nonlinear_gauss_result", lambda d: f"\n[2d] Nonlinear Gauss / Bilinear Cyclotomic (L={d['horizon_l']}, M={d['degree_m']}, K={d['k_prefix']}): pq_refl={d['pure_q_raw_refl_viols']}, pq_pole={d['pure_q_pole_diff_viols']}, mg_refl={d['mixed_g_raw_refl_viols']}, mg_sc={d['mixed_g_odd_c_scale_viols']}, norm_asym={d['mixed_g_norm_asym_count']}, ca_refl={d['cross_adelic_refl_viols']}, err={d['fft_vs_cyclo_max_err']}"),
    ("ostrowski_result", lambda d: f"\n[2e] Ostrowski Convergent-Carry Symbolic (L={d['horizon_l']}, |+|={d['n_aper_pos']}, |-|={d['n_aper_neg']}): admiss={d['ostrowski_admiss_viols']}, chris={d['christoffel_telescope_viols']}, recon={d['word_c_recon_viols']}, refl={d['centred_refl_viols']}, sym={d['sympy_matrix_viols']}, nonsc={d['odd_c_nonscalar_frac']}"),
    ("mitm_groebner_result", lambda d: f"\n[2f] Multi-Split MITM Groebner / Resultant / SNF (L={d['horizon_l']}, n={d['n_checked_leaves']}): lin_snf={d['universal_lin_snf_viols']}, lock_snf={d['exact_lock_snf_viols']}, plk={d['plucker_refl_viols']}, gb={d['groebner_elim_viols']}, res={d['resultant_parity_viols']}, s2_asym={d['foil1a_s2_asym_frac']}, res_asym={d['foil1a_res_asym_frac']}, v_rk={d['veronese_pos_rk']}/{d['veronese_neg_rk']}/{d['veronese_rnd_rk']}"),
    ("runlength4_result", lambda d: f"\n[2g] 4-State Run-Length Resolvent (p0={d['critical_slope_log3_2']}): no00={d['no00_p_typ']}, no000={d['no000_p_typ']}, no0000={d['no0000_p_typ']}, full={d['full_p_typ']}, crit_z2_no000={d['no000_crit_z2']}, crit_z2_no0000={d['no0000_z3_1_crit_z2']}, pure_z3_blocked={d['pure_z3_cannot_stabilise']}, k00_eq={d['k00_projection_exact']}, viols={d['exact_viols']}"),
    ("padic_lte_result", lambda d: f"\n[2h] Multi-Prime p-Adic LTE Run-Pair Algebra (L={d['horizon_l']}, n_aper={d['n_aper_leaves']}, haar={d['haar_vp_bit_mean']}): lte_v={d['lte_viols']}, p7_p17_v={d['lag2_p7_p17_viols']}, sym_v={d['sympy_viols']}, sh2l_v={d['shift_2l_viols']}, f1a_sh_frac={d['foil1a_shift_frac']}, viols={d['exact_viols']}"),
    ("local_time_flow_result", lambda d: f"\n[2i] Local-Time Signed-Flow (#597 Pillar 4, L={d['horizon_l']}, n_aper={d['n_aper_leaves']}): p4_v={d['pillar4_viols']}, tele_v={d['sympy_telescope_viols']}, k1_v={d['sympy_k1_negation_viols']}, qq_v={d['sympy_qq_dual_viols']}, f2_brk={d['foil2_broken']}, viols={d['exact_viols']}"),
    ("cobham_2d_result", lambda d: f"\n[2j] Bi-Radix 2D Cobham (L={d['horizon_l']}, n_aper={d['n_aper_leaves']}): g2_v={d['gf2_bitsliced_viols']}, g3_v={d['gf3_bitsliced_viols']}, b1_v={d['bit1_lock_viols']}, twos_v={d['twos_comp_refl_viols']}, t0_v={d['trit0_scalar_hankel_viols']}, threes_v={d['threes_comp_refl_viols']}, par_v={d['parity_sum_viols']}, f2_brk={d['foil2_broken']}, pow2=({d['cobham_pow2_bin_rk']},{d['cobham_pow2_ter_rk']}), viols={d['exact_viols']}"),
    ("complex_laplace_result", lambda d: f"\n[2k] Complex Tree Laplace Saddle (L={d['horizon_l']}, n_exc={d['n_pos_exc']}): rec_v={d['rec_poly_viols']}, dual_v={d['duality_viols']}, m4_v={d['mod4_refl_viols']}, cr_v={d['cauchy_res_viols']}, f2_brk={d['foil2_broken']}, rd=({d['pos_min_root_dist']},{d['neg_min_root_dist']}), viols={d['exact_viols']}"),
)


def _print_symbolic_triage(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        "=== Surgical SymPy Triage "
        f"(mode={metrics['mode']}, has_sympy={metrics['has_sympy']}, "
        f"exact_viols={metrics['exact_viols']}, closed={metrics['collatz_conjecture_closed']}) ==="
    )
    t_rows = metrics.get("transfer_results", ())
    if t_rows:
        print("\n[1] Transfer-Matrix Resolvents:")
        print(
            _tbl(
                ("family", "dim", "dom_eig", "viols", "charpoly"),
                ("family", "dim", "dominant_eigenvalue", "exact_viols", "charpoly_factored"),
                t_rows,  # type: ignore[arg-type]
            )
        )
    tuple(
        map(
            lambda pair: print(pair[1](metrics[pair[0]])) if isinstance(metrics.get(pair[0]), dict) else None,  # type: ignore[arg-type]
            _SYMBOLIC_PRINTERS,
        )
    )
    snips = metrics.get("lean_templates", ())
    if snips:
        print(f"\n[3] Lean 4 Candidate Templates Emitted: {len(snips)}")  # type: ignore[arg-type]


def _handle_symbolic_triage(ns: argparse.Namespace) -> None:
    v_vals = parse_int_csv(str(ns.v_range))
    cfg = SymbolicTriageConfig(
        mode=str(ns.mode),
        horizon_l=int(ns.horizon_l),
        odd_a=int(ns.odd_a),
        v_range=tuple(v_vals) if v_vals else (0, 1, 2, 3),
    )
    res = SymbolicTriageAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_symbolic_triage)


def _print_rapid_triage(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        "=== Rapid Sub-Wall Triage Funnel "
        f"(subwall={metrics['subwall_filter']}, horizons={metrics['horizons']}, "
        f"total={metrics['total_tested']}, survived={metrics['survived_count']}, "
        f"exact_viols={metrics['exact_viols']}, closed={metrics['collatz_conjecture_closed']}) ==="
    )
    print(f"Killed counts: {metrics['killed_counts']}")
    print("\n[1] Scoreboard:")
    print(
        _tbl(
            ("id", "sw", "verdict", "stage", "foil1a_gap", "f1a_last", "m_first", "m_last", "trend", "fp"),
            (
                "hypothesis_id",
                "subwall",
                "verdict",
                "stage_killed",
                "foil1a_gap_max",
                "foil1a_margin_last",
                "null_margin_first",
                "null_margin_last",
                "slope_trend",
                "champion_false_kills",
            ),
            metrics["scoreboard"],  # type: ignore[arg-type]
        )
    )
    de_batch = str(metrics.get("dead_end_markdown_batch", ""))
    if de_batch:
        print("\n[2] Dead-End Skeleton Batch:\n" + de_batch)


def _handle_rapid_triage(ns: argparse.Namespace) -> None:
    horizons = parse_int_csv(str(ns.horizons))
    cfg = RapidTriageConfig(
        subwall=str(ns.subwall),
        horizons=tuple(horizons) if horizons else (6, 8, 10, 12),
        seed=int(ns.seed),
        emit_de_skeletons=bool(ns.emit_de_skeletons),
        batch=str(ns.batch),
    )
    res = RapidTriageAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_rapid_triage)


def _print_evolve_tree_codes(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        "=== Evolutionary Tree-Code Mutation Search "
        f"(track={metrics['track_filter']}, seed={metrics['seed']}, "
        f"numpy={metrics['has_numpy']}, sympy={metrics['has_sympy']}, "
        f"survived={metrics['survived_count']}, evals={metrics['total_evaluations']}, "
        f"closed={metrics['collatz_conjecture_closed']}) ==="
    )

    def _fmt_track(tr: Dict[str, object]) -> None:
        print(f"\n[{tr['track']}] verdict={tr['verdict']} evals={tr['total_evaluations']}")
        if "best_expr" in tr:
            print(f"  best_expr : {tr['best_expr']}")
            print(f"  best_sympy: {tr['best_sympy']}")
            print(f"  train_fit : {tr['best_train_fitness']}")
            bl = tr.get("blind_eval_15_16", ())
            l17 = tr.get("blind_eval_17", {})
            print(f"  blind_15_16: {tuple(map(lambda d: (d['horizon_l'], d['worst_foil'], d['worst_margin']), bl))}")  # type: ignore[arg-type]
            if isinstance(l17, dict) and l17:
                print(f"  blind_17   : ({l17.get('horizon_l')}, {l17.get('worst_foil')}, {l17.get('worst_margin')})")
        elif "aggregator_runs" in tr:
            tuple(
                map(
                    lambda ar: print(
                        f"  agg={ar['aggregator']} verdict={ar['verdict']} "
                        f"tr={ar['train_eval']['std_margin']} va={ar['val_eval']['std_margin']} "
                        f"bl={ar['blind_deep_eval']['std_margin']} fp={ar['blind_deep_eval']['champ_false_kills']} "
                        f"expr={ar['best_expr']}"
                    ),
                    tr["aggregator_runs"],  # type: ignore[arg-type]
                )
            )
        else:
            p3 = tr.get("positive_no000", {})
            s3 = tr.get("signed_full", {})
            print(f"  positive_no000: {p3}")
            print(f"  signed_full   : {s3}")

    tuple(map(_fmt_track, metrics["tracks"]))  # type: ignore[arg-type]


def _handle_evolve_tree_codes(ns: argparse.Namespace) -> None:
    cfg = TreeCodeEvolutionConfig(
        track=str(ns.track),
        generations=int(ns.generations),
        pop_size=int(ns.pop_size),
        islands=int(ns.islands),
        es_generations=int(ns.es_generations),
        seed=int(ns.seed),
    )
    res = TreeCodeEvolutionAnalyzer(cfg).run_all()
    payload: Dict[str, object] = {"probe": "evolve-tree-codes", "metrics": res}
    _EMITTER.emit(payload, bool(ns.json), _print_evolve_tree_codes)


def _print_unwrapped_poly_intgap(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        "=== Unwrapped Z[q]/F_p[q], Exact Global Minima, & h_min=2 Int-vs-Real Gap "
        f"(mode={metrics['mode']}, exact_viols={metrics['exact_viols']}, closed={metrics['collatz_conjecture_closed']}) ==="
    )
    p1 = metrics.get("poly_core")
    if isinstance(p1, dict):
        print(
            f"\n[Pillar 1] Unwrapped Z[q]/F_p[q]: max_l={p1['max_l']}, viols={p1['exact_viols']}, "
            f"recip_viols={p1['recip_viols']}, max_delta_err={p1['max_delta_recip_err']}, "
            f"always_sep={p1['always_separated_metrics']}"
        )
    p2 = metrics.get("boundary_minima")
    if isinstance(p2, dict):
        print(f"\n[Pillar 2] Exact Minima: max_l={p2['max_l']}, scan_bits={p2['scan_bits']}, viols={p2['exact_viols']}, poisson={p2['poisson_rate']}")
        print(
            _tbl(
                ("map", "cert_L", "last_z", "jumps", "dL", "gamma_tail", "graze_f"),
                ("label", "certified_max_l", "last_z_min", "n_jumps", "mean_jump_dl", "gamma_tail", "mean_cov_v2"),
                tuple(
                    map(
                        lambda m: {
                            "label": m["label"],
                            "certified_max_l": m["certified_max_l"],
                            "last_z_min": m["last_z_min"],
                            "n_jumps": m["n_jumps"],
                            "mean_jump_dl": m["mean_jump_dl"],
                            "gamma_tail": m["gamma_tail"],
                            "mean_cov_v2": m["graze"]["graze_frac"],
                        },
                        p2["maps"],  # type: ignore[arg-type]
                    )
                ),
            )
        )
    p3 = metrics.get("int_vs_real_gap")
    if isinstance(p3, dict):
        print(
            f"\n[Pillar 3] Int-vs-Real Gap (h_min=2, 000-free): bits={p3['bit_levels']}, "
            f"dp_viols={p3['dp_viols']}, rp_viols={p3['runpair_viols']}, words={p3['word_admissibility_k4']}"
        )


def _handle_unwrapped_poly_intgap(ns: argparse.Namespace) -> None:
    cfg = UnwrappedPolyAndIntGapConfig(
        mode=str(ns.mode),
        poly_max_l=int(ns.poly_max_l),
        seed=int(ns.seed),
    )
    res = UnwrappedPolyAndIntGapAnalyzer(cfg).run_all()
    payload: Dict[str, object] = {"probe": "unwrapped-poly-intgap", "metrics": res}
    _EMITTER.emit(payload, bool(ns.json), _print_unwrapped_poly_intgap)


def _print_base6_ca_srs(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        "=== Base-6 CA / Collatz SRS / Myhill-Nerode DFA "
        f"(mode={metrics['mode']}, verdict={metrics['verdict']}, "
        f"survived={metrics['survived_pillars']}/{metrics['total_pillars']}, "
        f"viols={metrics['exact_viols']}, closed={metrics['collatz_conjecture_closed']}) ==="
    )
    p1 = metrics.get("ca_pillar")
    if isinstance(p1, dict):
        print(
            f"\n[Pillar 1] Kari Base-6 CA: viols={p1['exact_viols']}, "
            f"outside_all_foils={p1['ensemble_outside_all_foils']}"
        )
    p2 = metrics.get("srs_pillar")
    if isinstance(p2, dict):
        print(
            f"\n[Pillar 2] SRS Matrices/Arctic: has_scipy={p2['has_scipy']}, max_dim={p2['max_dim']}, "
            f"viols={p2['exact_viols']}, pos_proved={p2['pos_proved_full']}, foil_proved={p2['foil_proved_full']}"
        )
    p3 = metrics.get("dfa_pillar")
    if isinstance(p3, dict):
        print(
            f"\n[Pillar 3] Base-6 Myhill-Nerode DFA: horizons={p3['horizons']}, "
            f"breaks_iso={p3['raw_b6_breaks_iso_count']}, always_sep={p3['always_separated_metrics']}, "
            f"viols={p3['exact_viols']}"
        )


def _handle_base6_ca_srs(ns: argparse.Namespace) -> None:
    cfg = Base6CaSrsConfig(
        mode=str(ns.mode),
        dfa_max_l=int(ns.dfa_max_l),
        srs_max_dim=int(ns.srs_max_dim),
        seed=int(ns.seed),
    )
    res = Base6CaSrsAnalyzer(cfg).run_all()
    payload: Dict[str, object] = {"probe": "base6-ca-srs", "metrics": res}
    _EMITTER.emit(payload, bool(ns.json), _print_base6_ca_srs)


def _print_bit_circuit_proof(payload: Dict[str, object]) -> None:
    m: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(f"Bit-Circuit Proof Complexity ({m['mode']}): verdict={m['verdict']}, survived={m['survived_pillars']}/{m['total_pillars']}, exact_viols={m['exact_viols']}, closed={m['collatz_conjecture_closed']}")
    p1 = m.get("anf_robdd_pillar")
    if isinstance(p1, dict):
        print(f"  [Pillar 1 ANF/ROBDD] slices={p1['n_slices']}, late={p1['n_late_slices']}, always_sep={p1['always_separated_metrics']}, viols={p1['exact_viols']}")
    p2 = m.get("sa_milp_pillar")
    if isinstance(p2, dict):
        print(f"  [Pillar 2 SA-1/MILP] scipy={p2['has_scipy']}, fa_v={p2['fa_facet_viols']}, pos_unsat={p2['n_pos_unsat_cases']}, farkas_unsat={p2['n_sa1_exact_farkas_unsat']}, viols={p2['exact_viols']}")
    p3 = m.get("pc_f2_pillar")
    if isinstance(p3, dict):
        print(f"  [Pillar 3 F2-PC/ANF] sympy={p3['has_sympy']}, pos_pc23_unsat={p3['n_pos_pc23_unsat']}, anf_sep_all_b={p3['anf_sep_all_b']}, viols={p3['exact_viols']}")


def _handle_bit_circuit_proof(ns: argparse.Namespace) -> None:
    cfg = BitCircuitProofConfig(mode=str(ns.mode), max_b=int(ns.max_b), seed=int(ns.seed))
    res = BitCircuitProofAnalyzer(cfg).run_all()
    payload: Dict[str, object] = {"probe": "bit-circuit-proof", "metrics": res}
    _EMITTER.emit(payload, bool(ns.json), _print_bit_circuit_proof)


def _print_proof_complexity_cuts(payload: Dict[str, object]) -> None:
    m: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(f"Proof Complexity Cuts/SAT/mod-3 ({m['mode']}): verdict={m['verdict']}, survived={m['survived_pillars']}/{m['total_pillars']}, exact_viols={m['exact_viols']}, closed={m['collatz_conjecture_closed']}")
    p1 = m.get("cuts_pillar")
    if isinstance(p1, dict):
        print(f"  [Pillar 1 Cuts/CG/Split] scipy={p1['has_scipy']}, cases={p1['n_cases']}, pos_unsat={p1['n_pos_unsat_cases']}, cg_farkas_unsat={p1['n_pos_cg_exact_farkas_unsat']}, viols={p1['exact_viols']}")
    p2 = m.get("sat_res_pillar")
    if isinstance(p2, dict):
        print(f"  [Pillar 2 Tseitin/DPLL/BD] cases={p2['n_cases']}, pos_up_fl_unsat={p2['pos_up_fl_unsat']}, sub_bd_sep={p2['sublinear_backdoor_sep']}, viols={p2['exact_viols']}")
    p3 = m.get("mod3_ext_pillar")
    if isinstance(p3, dict):
        print(f"  [Pillar 3 mod-3/mod-9 Ext] cases={p3['n_cases']}, sound_v={p3['sound_viols']}, pos_dy_m3_unsat={p3['n_pos_m3_lp_unsat']}/{p3['n_pos_dy_cases']}, viols={p3['exact_viols']}")


def _handle_proof_complexity_cuts(ns: argparse.Namespace) -> None:
    cfg = ProofComplexityCutsConfig(
        mode=str(ns.mode), max_b=int(ns.max_b), sat_max_b=int(ns.sat_max_b),
        cg_rounds=int(ns.cg_rounds), seed=int(ns.seed),
    )
    res = ProofComplexityCutsAnalyzer(cfg).run_all()
    payload: Dict[str, object] = {"probe": "proof-complexity-cuts", "metrics": res}
    _EMITTER.emit(payload, bool(ns.json), _print_proof_complexity_cuts)


def _print_algebraic_sos_pb_proof(payload: Dict[str, object]) -> None:
    m: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(f"Algebraic PC_Q/CS-SOS-2/CDCL+PB ({m['mode']}): verdict={m['verdict']}, survived={m['survived_pillars']}/{m['total_pillars']}, exact_viols={m['exact_viols']}, closed={m['collatz_conjecture_closed']}")
    p1 = m.get("pc_q_pillar")
    if isinstance(p1, dict):
        print(f"  [Pillar 1 PC_Q] cases={p1['n_cases']}, sound_v={p1['sound_viols']}, pos_dy_unsat={p1['n_pos_dy_exact_unsat']}/{p1['n_pos_dy']}, viols={p1['exact_viols']}")
    p2 = m.get("sos2_pillar")
    if isinstance(p2, dict):
        print(f"  [Pillar 2 CS-SOS-2] scipy={p2['has_scipy']}, cases={p2['n_cases']}, sound_v={p2['sound_viols']}, pos_dy_unsat={p2['n_pos_dy_unsat']}/{p2['n_pos_dy']}, max_drop={p2['max_pos_dy_w_sum_drop']}, viols={p2['exact_viols']}")
    p3 = m.get("cdcl_pb_pillar")
    if isinstance(p3, dict):
        print(f"  [Pillar 3 CDCL+PB] cases={p3['n_cases']}, sound_v={p3['sound_viols']}, viols={p3['exact_viols']}")


def _handle_algebraic_sos_pb_proof(ns: argparse.Namespace) -> None:
    cfg = AlgebraicSosPbProofConfig(
        mode=str(ns.mode), pc_max_b=int(ns.pc_max_b), sos_max_b=int(ns.sos_max_b),
        cdcl_max_b=int(ns.cdcl_max_b), sos_rounds=int(ns.sos_rounds),
        max_conflicts=int(ns.max_conflicts), seed=int(ns.seed),
    )
    res = AlgebraicSosPbProofAnalyzer(cfg).run_all()
    payload: Dict[str, object] = {"probe": "algebraic-sos-pb-proof", "metrics": res}
    _EMITTER.emit(payload, bool(ns.json), _print_algebraic_sos_pb_proof)


def _print_bit_polytope_cuts(payload: Dict[str, object]) -> None:
    m: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(f"Bit-Polytope Cutting Planes ({m['mode']}): verdict={m['verdict']}, survived={m['survived_pillars']}/{m['total_pillars']}, sound_v={m['sound_viols']}, exact_viols={m['exact_viols']}, closed={m['collatz_conjecture_closed']}")
    p1 = m.get("cg_pillar")
    if isinstance(p1, dict):
        print(f"  [Pillar 1 CG Rank-1/2] scipy={p1['has_scipy']}, cases={p1['n_cases']}, sound_v={p1['sound_viols']}, pos_dy_unsat={p1['n_pos_dy_unsat']}/{p1['n_pos_dy']}, max_drop={p1['max_pos_dy_drop']}, raw_fp={p1['raw_false_refutes']}")
    p2 = m.get("split_pillar")
    if isinstance(p2, dict):
        print(f"  [Pillar 2 Balas Splits] scipy={p2['has_scipy']}, cases={p2['n_cases']}, sound_v={p2['sound_viols']}, pos_dy_unsat={p2['n_pos_dy_unsat']}/{p2['n_pos_dy']}, max_drop={p2['max_pos_dy_drop']}, raw_fp={p2['raw_false_refutes']}")
    p3 = m.get("sa2_nplus_pillar")
    if isinstance(p3, dict):
        print(f"  [Pillar 3 SA-2 / N_+] scipy={p3['has_scipy']}, sympy={p3['has_sympy']}, cases={p3['n_cases']}, sound_v={p3['sound_viols']}, pos_dy_unsat={p3['n_pos_dy_unsat']}/{p3['n_pos_dy']}, max_drop={p3['max_pos_dy_drop']}, raw_fp={p3['raw_false_refutes']}")


def _handle_bit_polytope_cuts(ns: argparse.Namespace) -> None:
    cfg = BitPolytopeCuttingPlanesConfig(
        mode=str(ns.mode), max_b=int(ns.max_b), cg_rounds=int(ns.cg_rounds),
        split_rounds=int(ns.split_rounds), psd_rounds=int(ns.psd_rounds), seed=int(ns.seed),
    )
    res = BitPolytopeCuttingPlanesAnalyzer(cfg).run_all()
    payload: Dict[str, object] = {"probe": "bit-polytope-cuts", "metrics": res}
    _EMITTER.emit(payload, bool(ns.json), _print_bit_polytope_cuts)


def _print_sat_proof_anatomy(payload: Dict[str, object]) -> None:
    m: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(f"SAT Proof Anatomy ({m['mode']}): verdict={m['verdict']}, survived={m['survived_pillars']}/{m['total_pillars']}, proof_errs={m['proof_verify_errors']}, crit_errs={m['mus_crit_verify_errors']}, sound_v={m['sound_viols']}, false_ref={m['false_refutes']}, closed={m['collatz_conjecture_closed']}")
    p1 = m.get("cdcl_width_pillar")
    if isinstance(p1, dict):
        print(f"  [Pillar 1 CDCL/Width] cases={p1['n_cases']}, sat_ctrls={p1['n_sat_controls']}, w_sep={p1['monotone_width_sep']}, res3_pos={p1['res3_pos_dy_unsat']}, res3_foil={p1['res3_foil_dy_unsat']}, p_errs={p1['proof_verify_errors']}")
    p2 = m.get("treewidth_bd_pillar")
    if isinstance(p2, dict):
        print(f"  [Pillar 2 TW/Backdoors] cases={p2['n_cases']}, tw_sep={p2['monotone_tw_sep']}, sub_int_bd={p2['pos_sublinear_internal_bd']}, p_errs={p2['proof_verify_errors']}")
    p3 = m.get("mus_pillar")
    if isinstance(p3, dict):
        print(f"  [Pillar 3 MUS Anatomy] cases={p3['n_cases']}, grp_sep={p3['monotone_group_mus_sep']}, p_errs={p3['proof_verify_errors']}, crit_errs={p3['mus_crit_verify_errors']}")


def _handle_sat_proof_anatomy(ns: argparse.Namespace) -> None:
    raw_maps = str(getattr(ns, "maps", "")).strip()
    maps_tup = tuple(filter(bool, map(lambda s: s.strip(), raw_maps.split(",")))) if raw_maps else ()
    cfg = SatProofAnatomyConfig(
        mode=str(ns.mode), max_b=int(ns.max_b),
        max_conflicts=int(ns.max_conflicts), max_mus_core=int(ns.max_mus_core),
        maps=maps_tup, seed=int(ns.seed),
    )
    res = SatProofAnatomyAnalyzer(cfg).run_all()
    payload: Dict[str, object] = {"probe": "sat-proof-anatomy", "metrics": res}
    _EMITTER.emit(payload, bool(ns.json), _print_sat_proof_anatomy)


def _print_signed_digit_bt(payload: Dict[str, object]) -> None:
    m: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(f"=== Signed-Digit NAF_2/BT_3 (mode={m['mode']}, verdict={m['verdict']}, surv={m['n_pillars_survived']}, viols={m['exact_viols']}, fk_errs={m['farkas_verify_errors']}, closed={m['collatz_conjecture_closed']}) ===")


def _handle_signed_digit_bt(ns: argparse.Namespace) -> None:
    cfg = SignedDigitBtConfig(
        mode=str(ns.mode), max_sample=int(ns.max_sample),
        max_orbit_steps=int(ns.max_orbit_steps), seed=int(ns.seed),
    )
    payload: Dict[str, object] = {"probe": "signed-digit-bt", "metrics": SignedDigitBtAnalyzer(cfg).run_all()}
    _EMITTER.emit(payload, bool(ns.json), _print_signed_digit_bt)


def _print_padic_cf(payload: Dict[str, object]) -> None:
    m: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(f"=== p-Adic Continued Fractions (mode={m['mode']}, verdict={m['verdict']}, surv={m['n_pillars_survived']}, viols={m['exact_viols']}, p_gt1={m['period_gt1_count']}, fk_errs={m['farkas_verify_errors']}, closed={m['collatz_conjecture_closed']}) ===")


def _handle_padic_cf(ns: argparse.Namespace) -> None:
    cfg = PadicCFConfig(
        mode=str(ns.mode), max_sample=int(ns.max_sample),
        max_orbit_steps=int(ns.max_orbit_steps), seed=int(ns.seed),
    )
    payload: Dict[str, object] = {"probe": "padic-cf", "metrics": PadicCFAnalyzer(cfg).run_all()}
    _EMITTER.emit(payload, bool(ns.json), _print_padic_cf)


def _print_coding_delsarte(payload: Dict[str, object]) -> None:
    m: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(f"=== Coding / MacWilliams / Delsarte / RM (mode={m['mode']}, verdict={m['verdict']}, surv={m['n_pillars_survived']}/{m['total_pillars']}, viols={m['exact_viols']}, dual_v={m['delsarte_dual_viols']}, compl_v={m['complement_invariance_viols']}, closed={m['collatz_conjecture_closed']}) ===")


def _handle_coding_delsarte(ns: argparse.Namespace) -> None:
    cfg = CodingDelsarteConfig(mode=str(ns.mode), max_b=int(ns.max_b), seed=int(ns.seed))
    payload: Dict[str, object] = {"probe": "coding-delsarte", "metrics": CodingDelsarteAnalyzer(cfg).run_all()}
    _EMITTER.emit(payload, bool(ns.json), _print_coding_delsarte)


def _print_sliding_window_int_hull(payload: Dict[str, object]) -> None:
    m: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        f"=== Sliding-Window Integer Hull (verdict={m['verdict']}, max_b={m['max_b']}, "
        f"finite_cliff={m['finite_cliff_3x1']}, false_refutes={m['false_refutes']}, "
        f"sound_viols={m['sound_viols']}, closed={m['collatz_conjecture_closed']}) ==="
    )
    print(f"  3x+1 K_crit: {m['unsat_3x1_k_crit']}")


def _handle_sliding_window_int_hull(ns: argparse.Namespace) -> None:
    maps_raw = str(ns.maps).strip()
    maps_t = tuple(filter(bool, map(str.strip, maps_raw.split(",")))) if maps_raw else ("3x+1", "3x-1_exc", "3x+5_exc", "5x+1")
    cfg = SlidingWindowIntHullConfig(
        max_b=int(ns.max_b),
        time_limit=float(ns.time_limit),
        maps=maps_t,
    )
    payload: Dict[str, object] = {"probe": "sliding-window-int-hull", "metrics": SlidingWindowIntHullAnalyzer(cfg).run_all()}
    _EMITTER.emit(payload, bool(ns.json), _print_sliding_window_int_hull)


_REGISTRY = CliCommandRegistry(
    specs=(
        SubcommandSpec(
            name="sliding-window-int-hull",
            help_text="Run Overnight W02 critical sliding-window integer-hull horizon K >= B audit (B = 3..7)",
            args=(
                ArgSpec(("--max-b",), {"type": int, "default": 7}),
                ArgSpec(("--time-limit",), {"type": float, "default": 8.0}),
                ArgSpec(("--maps",), {"type": str, "default": ""}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_sliding_window_int_hull,
        ),
        SubcommandSpec(
            name="coding-delsarte",
            help_text="Run 3-pillar Hamming/MacWilliams, exact Fraction Delsarte LP, and Reed-Muller RM(1)/RM(2) campaign",
            args=(
                ArgSpec(("--mode",), {"choices": CODING_DELSARTE_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-b",), {"type": int, "default": 14}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_coding_delsarte,
        ),
        SubcommandSpec(
            name="padic-cf",
            help_text="Run 3-pillar Schneider 2-adic and Ruban/Browkin 3-adic continued-fraction campaign",
            args=(
                ArgSpec(("--mode",), {"choices": PADIC_CF_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-sample",), {"type": int, "default": 2500}),
                ArgSpec(("--max-orbit-steps",), {"type": int, "default": 650}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_padic_cf,
        ),
        SubcommandSpec(
            name="signed-digit-bt",
            help_text="Run 3-pillar NAF_2 and balanced-ternary (BT_3) orbit drift, C_L^{aper} sweep, and Fraction transfer-LP campaign",
            args=(
                ArgSpec(("--mode",), {"choices": SIGNED_DIGIT_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-sample",), {"type": int, "default": 128}),
                ArgSpec(("--max-orbit-steps",), {"type": int, "default": 650}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_signed_digit_bt,
        ),
        SubcommandSpec(
            name="sat-proof-anatomy",
            help_text="Run 3-pillar proof-logging CDCL/Res_k width, primal treewidth/backdoors, and exact/Group-MUS anatomy campaign",
            args=(
                ArgSpec(("--mode",), {"choices": SAT_ANATOMY_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-b",), {"type": int, "default": 8}),
                ArgSpec(("--max-conflicts",), {"type": int, "default": 1024}),
                ArgSpec(("--max-mus-core",), {"type": int, "default": 400}),
                ArgSpec(("--maps",), {"type": str, "default": ""}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_sat_proof_anatomy,
        ),
        SubcommandSpec(
            name="bit-polytope-cuts",
            help_text="Run 3-pillar CG rank-1/2, Balas disjunctive split, and full-adder SA-2/N_+ cutting-planes campaign",
            args=(
                ArgSpec(("--mode",), {"choices": BIT_POLYTOPE_CUTS_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-b",), {"type": int, "default": 8}),
                ArgSpec(("--cg-rounds",), {"type": int, "default": 2}),
                ArgSpec(("--split-rounds",), {"type": int, "default": 2}),
                ArgSpec(("--psd-rounds",), {"type": int, "default": 10}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_bit_polytope_cuts,
        ),
        SubcommandSpec(
            name="algebraic-sos-pb-proof",
            help_text="Run 3-pillar carry-free PC_Q, chordal-sparse CS-SOS-2, and CDCL/RoundingSat CP+div campaign",
            args=(
                ArgSpec(("--mode",), {"choices": ALGEBRAIC_SOS_PB_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--pc-max-b",), {"type": int, "default": 5}),
                ArgSpec(("--sos-max-b",), {"type": int, "default": 8}),
                ArgSpec(("--cdcl-max-b",), {"type": int, "default": 10}),
                ArgSpec(("--sos-rounds",), {"type": int, "default": 10}),
                ArgSpec(("--max-conflicts",), {"type": int, "default": 2048}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_algebraic_sos_pb_proof,
        ),
        SubcommandSpec(
            name="proof-complexity-cuts",
            help_text="Run 3-pillar cutting planes (CG/split), Tseitin CNF/DPLL/backdoors, and mod-3 extended lifting campaign",
            args=(
                ArgSpec(("--mode",), {"choices": PROOF_COMPLEXITY_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-b",), {"type": int, "default": 8}),
                ArgSpec(("--sat-max-b",), {"type": int, "default": 8}),
                ArgSpec(("--cg-rounds",), {"type": int, "default": 6}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_proof_complexity_cuts,
        ),
        SubcommandSpec(
            name="bit-circuit-proof",
            help_text="Run 3-pillar unwrapped Boolean/ROBDD, `{0,1}` full-adder polytope SA-1/MILP, and F_2 Polynomial Calculus campaign",
            args=(
                ArgSpec(("--mode",), {"choices": BIT_CIRCUIT_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-b",), {"type": int, "default": 14}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_bit_circuit_proof,
        ),
        SubcommandSpec(
            name="base6-ca-srs",
            help_text="Run 3-pillar Kari base-6 CA, Zantema/base-6 SRS natural/Arctic matrices, and base-6 Myhill-Nerode DFA campaign",
            args=(
                ArgSpec(("--mode",), {"choices": BASE6_CA_SRS_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--dfa-max-l",), {"type": int, "default": 14}),
                ArgSpec(("--srs-max-dim",), {"type": int, "default": 3}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_base6_ca_srs,
        ),
        SubcommandSpec(
            name="unwrapped-poly-intgap",
            help_text="Run 3-pillar unwrapped Z[q]/F_p[q], exact global minima, and h_min=2 int-vs-real gap campaign",
            args=(
                ArgSpec(("--mode",), {"choices": UNWRAPPED_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--poly-max-l",), {"type": int, "default": 9}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_unwrapped_poly_intgap,
        ),
        SubcommandSpec(
            name="evolve-tree-codes",
            help_text="Run 3-track evolutionary GP/ES tree-code mutation search with blind hold-outs",
            args=(
                ArgSpec(("--track",), {"choices": ("all", "m1", "m2", "m3"), "default": "all"}),
                ArgSpec(("--generations",), {"type": int, "default": 40}),
                ArgSpec(("--pop-size",), {"type": int, "default": 32}),
                ArgSpec(("--islands",), {"type": int, "default": 4}),
                ArgSpec(("--es-generations",), {"type": int, "default": 60}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_evolve_tree_codes,
        ),
        SubcommandSpec(
            name="symbolic-triage",
            help_text="Run surgical SymPy transfer-matrix, cyclotomic-ray, and Lean-template triage",
            args=(
                ArgSpec(("--mode",), {"choices": SYMBOLIC_TRIAGE_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--horizon-l",), {"type": int, "default": 6}),
                ArgSpec(("--odd-a",), {"type": int, "default": 5}),
                ArgSpec(("--v-range",), {"type": str, "default": "0,1,2,3"}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_symbolic_triage,
        ),
        SubcommandSpec(
            name="rapid-triage",
            help_text="Run 3-stage batch triage funnel over Sub-walls A, B, and C",
            args=(
                ArgSpec(("--subwall",), {"choices": ("all", "A", "B", "C"), "default": "all"}),
                ArgSpec(("--batch",), {"choices": RAPID_TRIAGE_BATCH_CHOICES, "default": "default"}),
                ArgSpec(("--horizons",), {"type": str, "default": "6,8,10,12"}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--emit-de-skeletons",), {"action": "store_true"}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_rapid_triage,
        ),
    ),
    dest_attr="lab_command",
)


def register_lab_rapid_triage_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register `symbolic-triage` and `rapid-triage` subcommands under `cbr.py lab`."""
    _REGISTRY.register_all(lab_sub)


def dispatch_lab_rapid_triage_command(args: argparse.Namespace) -> bool:
    """Dispatch `symbolic-triage` or `rapid-triage`, returning True if handled."""
    return _REGISTRY.dispatch(args)


__all__ = [
    "dispatch_lab_rapid_triage_command",
    "register_lab_rapid_triage_subcommands",
]

# APAF Bioinformatics | cli_lab_rapid_triage.py | Approved | 2026-12-21
