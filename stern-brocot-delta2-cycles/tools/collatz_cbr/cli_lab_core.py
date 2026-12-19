"""Wall 1 Lab core and Lean #580-#593 CLI subcommands and formatters."""

from __future__ import annotations

import argparse
from typing import Dict

from .cli_framework import emit_output, format_table as _format_table, parse_int_csv
from .wall1_lab import (
    BallotSwapTrapezoidConfig,
    BallotSwapTrapezoidProbe,
    Base32Config,
    Base32NumerationProbe,
    BohrL2SieveConfig,
    BohrL2SieveProbe,
    CarryQuotientUnwrapConfig,
    CarryQuotientUnwrapProbe,
    CosetComplexDiamondConfig,
    CosetComplexDiamondProbe,
    DeterminantRankConfig,
    DeterminantRankProbe,
    DeterminantValuationConfig,
    FareyVertexLoudConfig,
    FareyVertexLoudProbe,
    GhostScanConfig,
    GhostScanProbe,
    HomogeneityProbe,
    HomogeneityProbeConfig,
    MellinCosetConfig,
    MellinCosetProbe,
    MultiCutTowerConfig,
    MultiCutTowerProbe,
    QuietSlabCofactorProbe,
    QuietSlabConfig,
    QuotientChainConfig,
    QuotientChainProbe,
    ThreeBlockHybridBohrConfig,
    ThreeBlockHybridBohrProbe,
    ThreeRegimeKInvariantConfig,
    ThreeRegimeKInvariantProbe,
    TransducerTwinGapKConfig,
    TransducerTwinGapKProbe,
    TransferCosetConfig,
    TransferCosetProbe,
    TwoAdicDeterminantValuationProbe,
    UpwardChainConfig,
    UpwardChainProbe,
    VerticalBase3CorridorConfig,
    VerticalBase3CorridorProbe,
    run_default_foil_suite,
)


def _print_lab_symbolic(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(f"=== Wall 1 Lab Direction 1: Homogeneity & Shifted-Defect Algebra (SymPy={metrics['has_sympy']}) ===")
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    rows = tuple(
        [
            r["name"],
            r["classification"],
            r["is_homogeneous"],
            r["symbolic_homogeneous"],
            r["numeric_scaling_invariant"],
            r["archimedean_sensitive"],
            r["multiplicative_sensitive"],
        ]
        for r in metrics["reports"]
    )
    print(_format_table(["hypothesis", "classification", "homog", "sym", "num_inv", "arch", "mult"], rows))
    concrete = metrics["shifted_defect_concrete"]
    print()
    print(
        f"Concrete shifted defect runs={concrete['runs']}: S={concrete['S']}, m={concrete['m']}, "
        f"zeroWordC={concrete['zeroWordC_factored']}, conservation_ok={concrete['conservation_identity_ok']}"
    )

def _print_lab_foil_screen(res: Dict[str, object]) -> None:
    print(f"=== Wall 1 Lab Layer 6: 5-Foil Adversarial Gate ({res['foil_count']} foil cases) ===")
    rows = tuple(
        [
            r["hypothesis_name"],
            r["verdict"],
            f"{r['primitive_summary']['passed']}/{r['primitive_summary']['total']}",
            f"{r['scaled_summary']['passed']}/{r['scaled_summary']['total']}",
            len(r["killed_by"]),
            r["killed_by"][0] if r["killed_by"] else "-",
        ]
        for r in res["reports"]
    )
    print(_format_table(["hypothesis", "verdict", "prim_pass", "scaled_pass", "kills", "first_killer"], rows))

def _print_lab_det_rank(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Direction 2: DeterminantRankProbe (SymPy={metrics['has_sympy']}, "
        f"pow3={metrics['include_pow3']}, max_deg={metrics['max_degree']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    rows = tuple(
        [
            sh["B"],
            sh["L"],
            sh["target"]["point_count"],
            sh["target"]["d_min"],
            sh["random_control"]["d_min"],
            sh["target"]["any_deficiency"],
            sh["foil1b_control"]["any_deficiency"],
            sh["foil3_control"]["any_deficiency"],
            sh["beats_random"],
        ]
        for sh in metrics["shells"]
    )
    print(_format_table(["B", "L", "pts", "d_min+", "d_min_rand", "def+", "def_f1b", "def_f3", "beats_rand"], rows))
    if metrics["kill_reason"]:
        print(f"Diagnosis: {metrics['kill_reason']}")

def _print_lab_ghost_scan(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Direction 3: GhostScanProbe (strict_ballot={metrics['strict_ballot_only']}, "
        f"seed={res['seed']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Tested: {metrics['total_supercritical_tested']} | Box Hits: {metrics['total_target_box_hits']}"
    )
    rows = tuple(
        [
            r["B"],
            r["k_runs"],
            r["S_max"],
            r["S_exhaustive_max"],
            r["regime"],
            r["total_supercritical_tested"],
            r["target_box_hits"],
            r["closest_near_misses"][0]["bits_above_box"] if r["closest_near_misses"] else "-",
        ]
        for r in metrics["regimes"]
    )
    print(_format_table(["B", "k_runs", "S_max", "S_exh", "regime", "tested", "hits", "min_bits_above"], rows))

def _print_lab_multi_cut(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Stage 1 Track A: MultiCutTowerProbe (FoilGate={metrics['foil_gate_verdict']} "
        f"prim={metrics['foil_gate_primitive']['passed']}/{metrics['foil_gate_primitive']['total']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Cut violations (real/shifted/k2/sat): "
        f"{metrics['real_orbit_cut_violations']}/{metrics['shifted_orbit_cut_violations']}/"
        f"{metrics['k2_tower_violations']}/{metrics['sat_tower_violations']} | "
        f"Box hits (k2/sat): {metrics['k2_box_hits']}/{metrics['sat_box_hits']}"
    )
    k2_rows = tuple(
        [
            r["B"],
            r["k2_words_tested"],
            r["tower_divisibility_violations"],
            r["box_hits"],
            r["min_bits_above_box"],
        ]
        for r in metrics["k2_rows"]
    )
    print(_format_table(["B", "k2_tested", "div_viol", "box_hits", "min_bits_above"], k2_rows))
    print()
    sat_rows = tuple(
        [
            r["B"],
            r["k_runs"],
            r["tested"],
            r["div_violations"],
            r["box_hits"],
            r["closest_near_miss"]["S"] if r["closest_near_miss"] else "-",
            r["closest_near_miss"]["bits_above_box"] if r["closest_near_miss"] else "-",
        ]
        for r in metrics["saturation_rows"]
    )
    print(_format_table(["B", "k_runs", "sat_tested", "div_viol", "box_hits", "near_S", "min_bits_above"], sat_rows))

def _print_lab_det_val(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Track B: TwoAdicDeterminantValuationProbe (deg={metrics['degree']}, mod_bits={metrics['mod_ball_bits']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    rows = tuple(
        [
            r["B"],
            r["cluster_mod_bits"],
            r["target"]["k_dim"],
            r["target"]["valuation_share"],
            r["same_ball_random"]["valuation_share"],
            r["foil1b_control"]["valuation_share"],
            r["foil3_control"]["valuation_share"],
            r["excess_vs_same_ball_random"],
            r["beats_same_ball_random"],
        ]
        for r in metrics["shells"]
    )
    print(_format_table(["B", "mod_r", "k_dim", "val_3x+1", "val_rand", "val_f1b", "val_f3", "excess", "beats"], rows))
    if metrics["kill_reason"]:
        print(f"Diagnosis: {metrics['kill_reason']}")

def _print_lab_quiet_slabs(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Track C: QuietSlabCofactorProbe (linear_in_k={metrics['tracks_linear_k']}, "
        f"non23_cofactors={metrics['has_generic_non23_cofactors']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | eq_violations: {metrics['eq_violations']}")
    rows = tuple(
        [
            r["B"],
            r["m1"],
            r["k"],
            r["min_path_max_dj"],
            r["global_max_dj"],
            r["global_worst_xi"],
            r["global_max_dj_over_k"],
            r["ridout_2log3_2_k"],
            r["global_worst_slab"]["c_non23_prime_count"] if r["global_worst_slab"] else 0,
            r["global_worst_slab"]["abc_quality"] if r["global_worst_slab"] else 0.0,
        ]
        for r in metrics["rows"]
    )
    print(
        _format_table(
            ["B", "m1", "k", "min_dj", "glob_dj", "xi*", "dj/k", "2log3_2*k", "non23_p", "abc_q"],
            rows,
        )
    )
    if metrics["kill_reason"]:
        print(f"Diagnosis: {metrics['kill_reason']}")

def _print_lab_bohr_l2(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(f"=== Wall 1 Lab Avenue 1: BohrL2SieveProbe (tau={metrics['tau_14_25']}, alg_viols={metrics['alg_violations']}) ===")
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    a_rows = tuple(
        [
            r["B"],
            r["delta_label"],
            r["k"],
            r["n_xi"],
            r["mean_swap_ub_sq"],
            r["est_full_D2_proxy"],
            r["tau_cap_2_tau_k"],
            r["min_loud_steps"],
            r["proxy_beats_tau_cap"],
        ]
        for r in metrics["part_a_rows"]
    )
    print(_format_table(["B", "delta", "k", "n_xi", "mean_sq", "est_D2", "2^(tau*k)", "min_loud", "beats"], a_rows))
    print()
    b_rows = tuple(
        [
            r["B"],
            r["k"],
            r["collatz_3x_plus_1"]["alg_violations"],
            r["collatz_3x_plus_1"]["D2_direct"],
            r["collatz_3x_plus_1"]["D2_random_ctrl"],
            r["collatz_3x_plus_1"]["bohr_l2_coupled_energy"],
            r["collatz_3x_plus_1"]["bohr_2block_cs_product"],
            r["collatz_3x_plus_1"]["cs_threshold_2_1plus_tau_k"],
            r["collatz_3x_plus_1"]["cs_beats_2_1plus_tau_k"],
        ]
        for r in metrics["part_b_rows"]
    )
    print(_format_table(["B", "k", "alg_v", "D2_dir", "D2_rand", "coupled", "cs_2blk", "cs_cap", "cs_ok"], b_rows))

def _print_lab_three_regime(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #589: ThreeRegimeKInvariantProbe "
        f"(zv4/par/cov/r2d/tK/int/s4/te/col={metrics['zv4_viols']}/{metrics['r2_par_viols']}/"
        f"{metrics['cov_viols']}/{metrics['r2_dich_viols']}/{metrics['r2_tilde_k_viols']}/"
        f"{metrics['int_viols']}/{metrics['step4_viols']}/{metrics['trap_escape_viols']}/"
        f"{metrics['collin_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"edges={metrics['total_edges_checked']} | long_pairs={metrics['total_long_pairs']} | "
        f"max_r3_on_long={metrics['max_r3_on_long_global']} | l2_decay={metrics['l2_monotone_decay']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["sum_g"],
            r["sum_g2"],
            r["sup_r1_viols"],
            r["sup_r2_viols"],
        ]
        for r in metrics["l2_energy"]["rows"]
    ]
    print(_format_table(["B", "k", "sum_g", "sum_g2", "sup_r1_v", "sup_r2_v"], rows))

def _print_lab_twin_transducer(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #590: TransducerTwinGapKProbe "
        f"(2d/zh/b2/end/pe/po/tb/cc/g2/k0/jlb={metrics['exact_2d_viols']}/{metrics['zh_prop_viols']}/"
        f"{metrics['bad2_zv_equiv_viols']}/{metrics['endpoint_zv_viols']}/"
        f"{metrics['pyth_even_viols']}/{metrics['pyth_odd_viols']}/{metrics['twin_bound_viols']}/"
        f"{metrics['cross_collin_viols']}/{metrics['gap2_viols']}/{metrics['k0_div_viols']}/"
        f"{metrics['diag_lb_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"zh_chk={metrics['zh_checked_total']} | mixed_r2_r3={metrics['total_mixed_r2_r3']} | "
        f"gap2_chk={metrics['gap2_checked_total']} | k_Jensen/B={metrics['k_jensen_ratio']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["sum_g2"],
            r["sum_h"],
            r["diag_lb"],
            r["diag_lb_viols"],
        ]
        for r in metrics["jensen_barrier"]["rows"]
    ]
    print(_format_table(["B", "k", "sum_g2", "sum_h", "diag_lb", "lb_viols"], rows))

def _print_lab_coset_diamond(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #591: CosetComplexDiamondProbe "
        f"(cid/cbd/tri/z4/twr/inj/pdiag/cw/df/ds/mc0/cs={metrics['coset_id_viols']}/"
        f"{metrics['coset_bound_viols']}/{metrics['trichotomy_viols']}/{metrics['z4_collapse_viols']}/"
        f"{metrics['tower_viols']}/{metrics['injectivity_viols']}/{metrics['parseval_diag_viols']}/"
        f"{metrics['cramer_weight_viols']}/{metrics['diamond_fact_viols']}/{metrics['diamond_sup_viols']}/"
        f"{metrics['minorant_c0_viols']}/{metrics['abscos_cs_lb_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"k2/k4/k8/lim={metrics['k2_ratio']}/{metrics['k4_ratio']}/{metrics['k8_ratio']}/{metrics['limit_ratio']} | "
        f"k_abscos_CS={metrics['k_abscos_cs_ratio']} | k_abscos_mean={metrics['k_abscos_mean_ratio']}"
    )
    rows = [
        [
            r["regime"],
            r["B"],
            r["k"],
            r["max_diff"],
            r["sum_mu2"],
            r["sum_diam2_u2"],
            r["sum_g2"],
        ]
        for r in metrics["diamond"]["rows"]
    ]
    print(_format_table(["regime", "B", "k", "max_diff", "sum_mu2", "sum_diam2_u2", "sum_g2"], rows))

def _print_lab_transfer_coset(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #592: TransferCosetProbe "
        f"(rec/sc/par/def/all/odd/hr/hp/st/mk/rig/d1/v1/msq/ub/l4/unw="
        f"{metrics['rec_viols']}/{metrics['scale_viols']}/{metrics['par_viols']}/"
        f"{metrics['deficit_viols']}/{metrics['all_l2_viols']}/{metrics['odd_l2_viols']}/"
        f"{metrics['ham_rec_viols']}/{metrics['ham_par_viols']}/{metrics['st_viols']}/"
        f"{metrics['mink_viols']}/{metrics['prefix_rigidity_viols']}/{metrics['diff_d1_viols']}/"
        f"{metrics['v1_inj_viols']}/{metrics['msq_viols']}/{metrics['ub_viols']}/"
        f"{metrics['l4_id_viols']}/{metrics['unwrap_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"rates(L2/L4/L6/Renyi2)={metrics['rate_l2']}/{metrics['rate_l4']}/"
        f"{metrics['rate_l6']}/{metrics['renyi2_limit']} | "
        f"L4_coeff={metrics['l4_max_coeff']} | spike_3m={metrics['max_mu_3m_topB']} | "
        f"mu1={metrics['mu_1_topB']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["st_max_err"],
            r["E_now"],
            r["mink_gap"],
            r["bulk_ratio"],
        ]
        for r in metrics["stopping_minkowski"]["rows"]
    ]
    print(_format_table(["B", "k", "st_err", "E_now", "mink_gap", "bulk_ratio"], rows))

def _print_lab_mellin_coset(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #593: MellinCosetProbe "
        f"(lte/q/eig/src/ho/vt/vm/qh/sad/van/rms/rec/umu/uv/cl/cs="
        f"{metrics['lte_viols']}/{metrics['q_viols']}/{metrics['eig_viols']}/"
        f"{metrics['src_viols']}/{metrics['ham_odd_viols']}/{metrics['v_twin_viols']}/"
        f"{metrics['v_mean_viols']}/{metrics['q_ham_viols']}/{metrics['saddle_viols']}/"
        f"{metrics['vanish_viols']}/{metrics['rms_viols']}/{metrics['recon_viols']}/"
        f"{metrics['uncond_mu_viols']}/{metrics['uncond_v_viols']}/{metrics['clone_viols']}/"
        f"{metrics['cs_id_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"contract={metrics['contract_angle_frac']} | alpha_crit(mu/V,d=0.06)={metrics['alpha_mu_06']}/"
        f"{metrics['alpha_v_06']} | top_CS={metrics['top_cs_val']} | "
        f"S4_diff_ratio={metrics['s4_diff_ratio_top']} | ham_spike={metrics['ham_spike_sq']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["vanish_max"],
            r["recon_err"],
            r["true_win"],
            r["main_term"],
            r["direct_coset"],
            r["uncond_ub"],
        ]
        for r in metrics["low_conductor"]["rows"]
    ]
    print(_format_table(["B", "k", "van_max", "rec_err", "true_win", "main", "coset_dir", "uncond_ub"], rows))

def _print_lab_vertical_base3(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #588: VerticalBase3CorridorProbe "
        f"(v/win/mod/step/cong/dich/sup2/kr={metrics['v_viols']}/{metrics['win_viols']}/"
        f"{metrics['mod_viols']}/{metrics['step_viols']}/{metrics['cong_viols']}/"
        f"{metrics['dich_viols']}/{metrics['sup2_viols']}/{metrics['kroot_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"min_R2={metrics['min_R2_global']} | p1_Glog={metrics['min_p1_G_log_global']} | "
        f"max_pEsc*sqrtP={metrics['max_pEsc_h1_sqrtP']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["generic_r"],
            r["generic_frac"],
            r["dich_viols"],
            r["sup2_viols"],
            r["min_R2_uncond"],
        ]
        for r in metrics["two_step"]["rows"]
    ]
    print(_format_table(["B", "k", "gen_r", "gen_frac", "dich_v", "sup2_v", "min_R2"], rows))

def _print_lab_farey_loud(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #587: FareyVertexLoudProbe "
        f"(step/u/div/nz/lc/sup={metrics['step_viols']}/{metrics['u_bound_viols']}/"
        f"{metrics['div_viols']}/{metrics['nonzero_viols']}/{metrics['lc_viols']}/{metrics['supermart_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"C_univ={metrics['c_universal']} | p1_G={metrics['min_p1_G_global']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["H0"],
            r["tested"],
            r["supermart_viols"],
            r["uncond_viols"],
            r["min_p1_G"],
            r["p_escape_G"],
            r["min_R_G"],
            r["max_Phi_wrap"],
        ]
        for r in metrics["vertex_loud"]["wrap_rows"]
    ]
    print(_format_table(["B", "k", "H0", "tested", "sup_v", "unc_v", "p1_G", "p_esc", "min_RG", "max_Phi"], rows))

def _print_lab_carry_unwrap(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #586: CarryQuotientUnwrapProbe "
        f"(inj/mono/wrap/tail/step={metrics['inj_viols']}/{metrics['mono_viols']}/"
        f"{metrics['wrap_id_viols']}/{metrics['tail_viols']}/{metrics['step_cong_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Foil2_sep={metrics['foil2_separated']} | p1_tube={metrics['min_p1_tube_global']}"
    )
    rows = [
        [
            r["B"],
            r["k"],
            r["exhaustive_fibres"],
            r["wrap_id_viols"],
            r["coll_bound_viols"],
            r["tail_viols"],
            r["step_cong_viols"],
            r["max_wrap_lin_ratio"],
            r["mean_coll_lin"],
        ]
        for r in metrics["carry_unwrap"]["rows"]
    ]
    print(_format_table(["B", "k", "exh", "wrap_v", "coll_v", "tail_v", "step_v", "max_rat", "mean_Coll_lin"], rows))

def _print_lab_ballot_trapezoid(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core #585: BallotSwapTrapezoidProbe "
        f"(incl/pin/fac/col_v={metrics['incl_viols']}/{metrics['pin_viols']}/"
        f"{metrics['fac_viols']}/{metrics['collinearity_mult_violations']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Foil2_sep={metrics['foil2_separated']} | p1_floor={metrics['p1_floor_ok']}"
    )
    b_rows = [
        [
            r["P"],
            r["B"],
            r["M"],
            r["prob_H_ge_2"],
            r["min_p1_interior"],
            r["max_ub_ballot"],
            r["min_loud_ballot"],
        ]
        for r in metrics["conditioned_bridge"]["rows"]
    ]
    print(_format_table(["P", "B", "M", "P(H>=2)", "min_p1", "max_ub", "min_loud"], b_rows))

def _print_lab_bohr_3block(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Core Attack: ThreeBlockHybridBohrProbe "
        f"(alg/zw/qr/col viols={metrics['alg_violations']}/{metrics['zero_wrap_violations']}/"
        f"{metrics['qr_injectivity_violations']}/{metrics['collinearity_violations']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"h0_beats={metrics['h0_top_beats_tau_crit']} | h_shift_clean={metrics['h_shift_clean']}"
    )
    fib_rows = [
        [
            r["B1"],
            r["a1"],
            r["unconstrained_card"],
            r["unconstrained_fiber"],
            r["unconstrained_max_mult"],
            r["strict_ballot_card"],
            r["strict_ballot_fiber"],
            r["strict_ballot_max_mult"],
        ]
        for r in metrics["fiber_audit"]["rows"]
    ]
    print(_format_table(["B1", "a1", "|W1|", "fib_W1", "max_W1", "|C1|", "fib_C1", "max_C1"], fib_rows))
    print()
    blk_rows = [
        [
            r["B"],
            "-".join(map(str, r["split"])),
            r["k"],
            r["alg_violations"],
            r["zero_wrap_violations"],
            r["h0_max_prod23_sq"],
            r["h0_linf_proxy"],
            r["weighted_lift_sum"],
            r["adv_cone_weighted"],
            r["tau_crit_cap"],
        ]
        for r in metrics["three_block_collatz_rows"]
    ]
    print(
        _format_table(
            ["B", "split", "k", "alg_v", "zw_v", "max_p23", "h0_linf", "w_lift", "adv_cone", "tau_cap"],
            blk_rows,
        )
    )

def _print_lab_upward_chain(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Avenue 2: UpwardChainProbe (mod4_viols={metrics['mod4_lock_violations']}, "
        f"21B_exits={metrics['wu_21B_upward_exits_B_le_12']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    rows = tuple(
        [
            r["B"],
            r["mult"],
            r["maps"]["collatz_3x+1"]["count_1shell"],
            r["maps"]["collatz_3x+1"]["count_2shell"],
            r["maps"]["collatz_3x+1"]["exp_2shell"],
            r["maps"]["foil1a_3x-1"]["exp_2shell"],
            r["maps"]["foil2_5x+1"]["exp_2shell"],
            r["maps"]["collatz_3x+1"]["mean_lag_steps"],
        ]
        for r in metrics["rows"]
    )
    print(_format_table(["B", "mult", "U1(3x+1)", "U2(3x+1)", "exp2(3+)", "exp2(3-)", "exp2(5+)", "mean_lag"], rows))
    if metrics["kill_reason"]:
        print(f"Diagnosis: {metrics['kill_reason']}")

def _print_lab_quotient_chain(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Avenue 3: QuotientChainProbe (rec/lte/seg viols="
        f"{metrics['recurrence_violations']}/{metrics['lte_v3_violations']}/{metrics['segment_bound_violations']}, "
        f"census_hits={metrics['exhaustive_census_hits']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | FoilGate={metrics['foil_gate_verdict']}")
    c_rows = tuple(
        [r["B"], r["seeds_checked"], r["s_max"], r["supercritical_periodic_hits"], r["max_periodic_tail_match_frac"]]
        for r in metrics["census_rows"]
    )
    print(_format_table(["B", "seeds", "S_max", "hits", "max_tail_match"], c_rows))

def _print_lab_base32(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Avenue 4: Base32NumerationProbe (alg_viols={metrics['algebraic_law_violations']}) ==="
    )
    print(f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']}")
    rows = tuple(
        [
            r["B"],
            r["surv_3x+1"]["p1"],
            r["random_odd"]["p1"],
            r["surv_3x-1"]["p1"],
            r["surv_5x+1"]["p1"],
            r["max_digit_freq_gap_vs_rand"],
            r["max_digit_freq_gap_vs_3x-1"],
        ]
        for r in metrics["rows"]
    )
    print(_format_table(["B", "p1(3x+1)", "p1(rand)", "p1(3x-1)", "p1(5x+1)", "gap_rand", "gap_3x-1"], rows))
    if metrics["kill_reason"]:
        print(f"Diagnosis: {metrics['kill_reason']}")


def register_lab_core_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register Wall 1 Lab core and Lean #580-#593 subcommands onto `lab_sub`."""
    p_sym = lab_sub.add_parser("symbolic", help="Run Direction 1 homogeneity & shifted-defect symbolic probe")
    p_sym.add_argument("--runs", type=str, default="2,2,3", help="Comma-separated alternating run lengths")
    p_sym.add_argument("--seed", type=int, default=42, help="Seed for numeric homogeneity samples")
    p_sym.add_argument("--json", action="store_true", help="Emit JSON")

    p_foil = lab_sub.add_parser("foil-screen", help="Screen reference Wall 1 hypotheses through 5-Foil FoilGate")
    p_foil.add_argument("--bits", type=str, default="6,8,10", help="Comma-separated Foil 1b shell bit widths")
    p_foil.add_argument("--json", action="store_true", help="Emit JSON")

    p_det = lab_sub.add_parser("det-rank", help="Run Direction 2 DeterminantRankProbe against matched controls")
    p_det.add_argument("--bits", type=str, default="6,8,10", help="Comma-separated shell bit widths")
    p_det.add_argument("--max-degree", type=int, default=5, help="Maximum polynomial degree")
    p_det.add_argument("--include-pow3", action="store_true", help="Include 3^m1 as 4th coordinate")
    p_det.add_argument("--live-core-only", action="store_true", help="Restrict to 4t+3 live-core seeds")
    p_det.add_argument("--mod-bits", type=int, default=16, help="2-adic modular rank bit width")
    p_det.add_argument("--seed", type=int, default=42, help="Deterministic seed for random control")
    p_det.add_argument("--json", action="store_true", help="Emit JSON")

    p_ghost = lab_sub.add_parser("ghost-scan", help="Run Direction 3 multi-run supercritical GhostScanProbe")
    p_ghost.add_argument("--bits", type=str, default="2,3,4", help="Comma-separated target shell bit widths")
    p_ghost.add_argument("--k-runs", type=str, default="1,2,3", help="Comma-separated zero-run counts k")
    p_ghost.add_argument("--exhaustive-cap", type=int, default=35000, help="Max C(S, 2k+1) for exhaustive regime")
    p_ghost.add_argument("--sample-size", type=int, default=4000, help="Sample size beyond exhaustive cap")
    p_ghost.add_argument("--exhaustive-only", action="store_true", help="Disable sampling beyond cap")
    p_ghost.add_argument("--strict-ballot-only", action="store_true", help="Filter to strict ballot words")
    p_ghost.add_argument("--seed", type=int, default=42, help="Deterministic sampling seed")
    p_ghost.add_argument("--json", action="store_true", help="Emit JSON")

    p_mc = lab_sub.add_parser("multi-cut", help="Run Stage 1 Track A multi-cut divisibility & k=5,6 saturation probe")
    p_mc.add_argument("--bits", type=str, default="2,3,4,5,6", help="Comma-separated target shell bit widths")
    p_mc.add_argument("--k-max", type=int, default=6, help="Maximum zero-run count k for saturation scan")
    p_mc.add_argument("--samples", type=int, default=3000, help="Saturation samples across B values")
    p_mc.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_mc.add_argument("--json", action="store_true", help="Emit JSON")

    p_dv = lab_sub.add_parser("det-val", help="Run Stage 2 Track B 2-adic/3-adic determinant valuation probe")
    p_dv.add_argument("--bits", type=str, default="6,8,10,12", help="Comma-separated target shell bit widths")
    p_dv.add_argument("--max-points", type=int, default=10, help="Max cluster points per Vandermonde square submatrix")
    p_dv.add_argument("--degree", type=int, default=2, help="Monomial basis degree")
    p_dv.add_argument("--mod-ball-bits", type=int, default=4, help="Congruence ball 2-adic bit depth")
    p_dv.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_dv.add_argument("--json", action="store_true", help="Emit JSON")

    p_qs = lab_sub.add_parser("quiet-slabs", help="Run Stage 2 Track C Bohr quiet-slab cofactor & radical probe")
    p_qs.add_argument("--bits", type=str, default="20,40,60,80,100", help="Comma-separated shell bit widths")
    p_qs.add_argument("--xi", type=str, default="1,5,7,11,25", help="Comma-separated Bohr frequencies xi")
    p_qs.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_qs.add_argument("--json", action="store_true", help="Emit JSON")

    p_bl2 = lab_sub.add_parser("bohr-l2", help="Run Avenue 1 L^2 Bohr sieve & 2-block 3-adic convolution probe")
    p_bl2.add_argument("--bits", type=str, default="20,40,60,80,100", help="Part A DP shell bit widths")
    p_bl2.add_argument("--conv-bits", type=str, default="10,12,14", help="Part B 2-block convolution bit widths")
    p_bl2.add_argument("--unbounded-xi", action="store_true", help="Scan full 1 <= xi < 2^(2k) without cap")
    p_bl2.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_bl2.add_argument("--json", action="store_true", help="Emit JSON")

    p_b3 = lab_sub.add_parser(
        "bohr-3block",
        help="Run 3-block hybrid C1 x W2 x W3 Bohr zero-wrap, DE-0208 fibre, h!=0 shift & collinearity audit",
    )
    p_b3.add_argument("--max-bits", type=int, default=27, help="Maximum total bit width B in default 3-block ladder")
    p_b3.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_b3.add_argument("--json", action="store_true", help="Emit JSON")

    p_bt = lab_sub.add_parser(
        "ballot-trapezoid",
        help="Run #585 even-step ballot swap-hypercube, discrete trapezoid transfer, & conditioned bridge audit",
    )
    p_bt.add_argument("--max-p", type=int, default=50, help="Maximum pair count P for conditioned bridge DP")
    p_bt.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_bt.add_argument("--json", action="store_true", help="Emit JSON")

    p_cu = lab_sub.add_parser(
        "carry-unwrap",
        help="Run #586 carry-quotient unwrap, ballot monotonicity, & effective two-log audit",
    )
    p_cu.add_argument("--max-bits", type=int, default=60, help="Maximum bit width B for carry unwrap & DP")
    p_cu.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_cu.add_argument("--json", action="store_true", help="Emit JSON")

    p_fl = lab_sub.add_parser(
        "farey-loud",
        help="Run #587 universal Farey-lifting lock, ballot log-concavity, & vertex-loud supermartingale audit",
    )
    p_fl.add_argument("--max-bits", type=int, default=60, help="Maximum bit width B for Farey-loud checks")
    p_fl.add_argument("--c-thresh", type=int, default=1067, help="Universal quiet-slab constant C")
    p_fl.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_fl.add_argument("--json", action="store_true", help="Emit JSON")

    p_vb = lab_sub.add_parser(
        "vertical-base3",
        help="Run #588 2D vertical recurrence, base-3 zero-block lock, & log-concave corridor audit",
    )
    p_vb.add_argument("--max-bits", type=int, default=60, help="Maximum bit width B for 2D vertical checks")
    p_vb.add_argument("--c-thresh", type=int, default=16, help="2-step vertical quiet threshold C")
    p_vb.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_vb.add_argument("--json", action="store_true", help="Emit JSON")

    p_tr = lab_sub.add_parser(
        "three-regime",
        help="Run #589 100%%-frequency 3-regime 2D partition, K(s,j) invariant, & 2x2 collinearity audit",
    )
    p_tr.add_argument("--max-bits", type=int, default=72, help="Maximum bit width B for 3-regime checks")
    p_tr.add_argument("--c-shell", type=int, default=24, help="Bohr shell threshold C_shell (C_quiet = 4*C_shell)")
    p_tr.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_tr.add_argument("--json", action="store_true", help="Emit JSON")

    p_tt = lab_sub.add_parser(
        "twin-transducer",
        help="Run #590 2D carry transducer, Pythagorean twin pairing, gap-K persistence, & Jensen barrier audit",
    )
    p_tt.add_argument("--max-bits", type=int, default=72, help="Maximum bit width B for twin/gap-K checks")
    p_tt.add_argument("--c-shell", type=int, default=24, help="Bohr shell threshold C_shell")
    p_tt.add_argument("--c-gap2", type=int, default=194, help="Gap-2 K-persistence threshold C_gap2")
    p_tt.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_tt.add_argument("--json", action="store_true", help="Emit JSON")

    p_cd = lab_sub.add_parser(
        "coset-diamond",
        help="Run #591 2^m-coset cyclotomic Z_half collapse, L-bit complex diamond, & |cos| barrier audit",
    )
    p_cd.add_argument("--max-bits", type=int, default=96, help="Maximum bit width B for coset checks")
    p_cd.add_argument("--max-diamond-bits", type=int, default=32, help="Maximum bit width B for diamond checks")
    p_cd.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_cd.add_argument("--json", action="store_true", help="Emit JSON")

    p_tc = lab_sub.add_parser(
        "transfer-coset",
        help="Run #592 2-adic Fourier transfer operator, prefix-rigid coset AM-GM, & r=3^m/L^4 spike audit",
    )
    p_tc.add_argument("--max-fft-bits", type=int, default=16, help="Maximum bit width B for FFT/transfer checks")
    p_tc.add_argument("--max-spike-bits", type=int, default=64, help="Maximum bit width B for r=3^m spike checks")
    p_tc.add_argument("--l-max", type=int, default=6, help="Maximum block width L for coset AM-GM checks")
    p_tc.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_tc.add_argument("--json", action="store_true", help="Emit JSON")

    p_mc2 = lab_sub.add_parser(
        "mellin-coset",
        help="Run #593 Dirichlet/Mellin conductor-shell eigenvalue, 91.8%%/93.2%% clearance, & top-shell CS barrier audit",
    )
    p_mc2.add_argument("--max-bits", type=int, default=16, help="Maximum bit width B for Mellin/transfer checks")
    p_mc2.add_argument("--max-ham-bits", type=int, default=14, help="Maximum bit width B for Hamming-slice checks")
    p_mc2.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_mc2.add_argument("--json", action="store_true", help="Emit JSON")

    p_uc = lab_sub.add_parser("upward-chain", help="Run Avenue 2 inter-shell upward-exit chain probe")
    p_uc.add_argument("--bits", type=str, default="6,8,10,12,14", help="Comma-separated shell bit widths")
    p_uc.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_uc.add_argument("--json", action="store_true", help="Emit JSON")

    p_qc = lab_sub.add_parser("quotient-chain", help="Run Avenue 3 odd-quotient recurrence & exhaustive census")
    p_qc.add_argument("--bits", type=str, default="2,3,4,5,6,7,8,9,10,11,12", help="Exhaustive census shell bit widths")
    p_qc.add_argument("--drift-bits", type=int, default=10, help="Shell bit width for drift & peak check")
    p_qc.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_qc.add_argument("--json", action="store_true", help="Emit JSON")

    p_b32 = lab_sub.add_parser("base32", help="Run Avenue 4 AFS base-3/2 numeration probe")
    p_b32.add_argument("--bits", type=str, default="8,10,12", help="Comma-separated shell bit widths")
    p_b32.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_b32.add_argument("--json", action="store_true", help="Emit JSON")


def dispatch_lab_core_command(args: argparse.Namespace) -> bool:
    """Execute one Wall 1 Lab core command if matched, returning True if handled."""
    subcmd = args.lab_command
    if subcmd == "symbolic":
        out = HomogeneityProbe().run(HomogeneityProbeConfig(seed=args.seed, symbolic_runs=parse_int_csv(args.runs))).to_dict()
        emit_output(out, args.json, _print_lab_symbolic)
    elif subcmd == "foil-screen":
        emit_output(run_default_foil_suite(bits_list=parse_int_csv(args.bits)), args.json, _print_lab_foil_screen)
    elif subcmd == "det-rank":
        cfg = DeterminantRankConfig(bits_list=parse_int_csv(args.bits), max_degree=args.max_degree, seed=args.seed, include_pow3=args.include_pow3, mod_bits=args.mod_bits, live_core_only=args.live_core_only)
        emit_output(DeterminantRankProbe().run(cfg).to_dict(), args.json, _print_lab_det_rank)
    elif subcmd == "ghost-scan":
        cfg = GhostScanConfig(bits_list=parse_int_csv(args.bits), k_runs_list=parse_int_csv(args.k_runs), exhaustive_cap=args.exhaustive_cap, sample_size=args.sample_size, seed=args.seed, exhaustive_only=args.exhaustive_only, strict_ballot_only=args.strict_ballot_only)
        emit_output(GhostScanProbe().run(cfg).to_dict(), args.json, _print_lab_ghost_scan)
    elif subcmd == "multi-cut":
        cfg = MultiCutTowerConfig(bits_list=parse_int_csv(args.bits), k_max=args.k_max, saturation_samples=args.samples, seed=args.seed)
        emit_output(MultiCutTowerProbe().run(cfg).to_dict(), args.json, _print_lab_multi_cut)
    elif subcmd == "det-val":
        cfg = DeterminantValuationConfig(bits_list=parse_int_csv(args.bits), max_points=args.max_points, degree=args.degree, mod_ball_bits=args.mod_ball_bits, seed=args.seed)
        emit_output(TwoAdicDeterminantValuationProbe().run(cfg).to_dict(), args.json, _print_lab_det_val)
    elif subcmd == "quiet-slabs":
        cfg = QuietSlabConfig(bits_list=parse_int_csv(args.bits), xi_candidates=parse_int_csv(args.xi), seed=args.seed)
        emit_output(QuietSlabCofactorProbe().run(cfg).to_dict(), args.json, _print_lab_quiet_slabs)
    elif subcmd == "bohr-l2":
        cfg = BohrL2SieveConfig(bits_list=parse_int_csv(args.bits), conv_bits_list=parse_int_csv(args.conv_bits), unbounded_xi=args.unbounded_xi, seed=args.seed)
        emit_output(BohrL2SieveProbe().run(cfg).to_dict(), args.json, _print_lab_bohr_l2)
    elif subcmd == "bohr-3block":
        base_cfgs = ThreeBlockHybridBohrConfig().configs
        filtered_cfgs = tuple(c for c in base_cfgs if c[0] <= args.max_bits)
        cfg = ThreeBlockHybridBohrConfig(configs=filtered_cfgs if filtered_cfgs else base_cfgs[:1], fiber_bits=tuple(b for b in (6, 8, 10, 12, 14, 16) if b <= max(6, args.max_bits - 6)), seed=args.seed)
        emit_output(ThreeBlockHybridBohrProbe().run(cfg).to_dict(), args.json, _print_lab_bohr_3block)
    elif subcmd == "ballot-trapezoid":
        base_p = BallotSwapTrapezoidConfig().p_bridge_list
        p_bridge = tuple(p for p in base_p if p <= args.max_p)
        cfg = BallotSwapTrapezoidConfig(p_bridge_list=p_bridge if p_bridge else base_p[:2], seed=args.seed)
        emit_output(BallotSwapTrapezoidProbe().run(cfg).to_dict(), args.json, _print_lab_ballot_trapezoid)
    elif subcmd == "carry-unwrap":
        emit_output(CarryQuotientUnwrapProbe().run(CarryQuotientUnwrapConfig(max_bits=args.max_bits, seed=args.seed)).to_dict(), args.json, _print_lab_carry_unwrap)
    elif subcmd == "farey-loud":
        emit_output(FareyVertexLoudProbe().run(FareyVertexLoudConfig(max_bits=args.max_bits, c_thresh=args.c_thresh, seed=args.seed)).to_dict(), args.json, _print_lab_farey_loud)
    elif subcmd == "vertical-base3":
        emit_output(VerticalBase3CorridorProbe().run(VerticalBase3CorridorConfig(max_bits=args.max_bits, c_thresh=args.c_thresh, seed=args.seed)).to_dict(), args.json, _print_lab_vertical_base3)
    elif subcmd == "three-regime":
        emit_output(ThreeRegimeKInvariantProbe().run(ThreeRegimeKInvariantConfig(max_bits=args.max_bits, c_shell=args.c_shell, seed=args.seed)).to_dict(), args.json, _print_lab_three_regime)
    elif subcmd == "twin-transducer":
        emit_output(TransducerTwinGapKProbe().run(TransducerTwinGapKConfig(max_bits=args.max_bits, c_shell=args.c_shell, c_gap2=args.c_gap2, seed=args.seed)).to_dict(), args.json, _print_lab_twin_transducer)
    elif subcmd == "coset-diamond":
        emit_output(CosetComplexDiamondProbe().run(CosetComplexDiamondConfig(max_bits=args.max_bits, max_diamond_bits=args.max_diamond_bits, seed=args.seed)).to_dict(), args.json, _print_lab_coset_diamond)
    elif subcmd == "transfer-coset":
        emit_output(TransferCosetProbe().run(TransferCosetConfig(max_fft_bits=args.max_fft_bits, max_spike_bits=args.max_spike_bits, l_max=args.l_max, seed=args.seed)).to_dict(), args.json, _print_lab_transfer_coset)
    elif subcmd == "mellin-coset":
        emit_output(MellinCosetProbe().run(MellinCosetConfig(max_bits=args.max_bits, max_ham_bits=args.max_ham_bits, seed=args.seed)).to_dict(), args.json, _print_lab_mellin_coset)
    elif subcmd == "upward-chain":
        emit_output(UpwardChainProbe().run(UpwardChainConfig(bits_list=parse_int_csv(args.bits), seed=args.seed)).to_dict(), args.json, _print_lab_upward_chain)
    elif subcmd == "quotient-chain":
        emit_output(QuotientChainProbe().run(QuotientChainConfig(census_bits_list=parse_int_csv(args.bits), drift_bits=args.drift_bits, seed=args.seed)).to_dict(), args.json, _print_lab_quotient_chain)
    elif subcmd == "base32":
        emit_output(Base32NumerationProbe().run(Base32Config(bits_list=parse_int_csv(args.bits), seed=args.seed)).to_dict(), args.json, _print_lab_base32)
    else:
        return False
    return True


# APAF Bioinformatics | cli_lab_core.py | Approved | 2026-12-19
