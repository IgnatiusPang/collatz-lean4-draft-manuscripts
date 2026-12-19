"""Wall 1 Lab post-L2 zero-Lean sprint CLI subcommands (DE-0236+)."""

from __future__ import annotations

import argparse
from typing import Dict

from .cli_framework import emit_output, format_table as _format_table
from .wall1_lab import (
    MahlerIncidenceSyracuseConfig,
    MahlerIncidenceSyracuseProbe,
    RenormDiscrepancyConfig,
    RenormDiscrepancyProbe,
    SaddleGowersUltrametricConfig,
    SaddleGowersUltrametricProbe,
    TargetBenfordCircuitConfig,
    TargetBenfordCircuitProbe,
    ToeplitzSieveSliceConfig,
    ToeplitzSieveSliceProbe,
)


def _print_lab_renorm_discrepancy(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab v_3-Renorm Peeling, Dyadic ET Discrepancy, & Stopping/Repulsion Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1=0? "
        f"{a1['v_peel_viols']}/{a1['nonwrap_viols']}/{a1['renorm_viols']}/"
        f"{a1['phys_id_viols']}/{a1['refl_viols']}/{a1['global_f1a_viols']}/{a1['bal_viols']}/{a1['f5_viols']}, "
        f"a2={a2['ker_dom_viols']}/{a2['f1a_disc_viols']}/{a2['f1a_l1ker_viols']}/{a2['bal_viols']}/{a2['f5_viols']}, "
        f"a3={a3['alg_viols']}/{a3['pos_stop_viols']}/{a3['v2_bound_viols']}, a4={a4['foil_div_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["B", "k", "v0_abs", "vge1_abs", "v_strat_tri", "top_cs", "max_phys_all", "max_phys_nz", "dx0=0", "dx0=1", "sw_f1a"],
            [
                [
                    r["b"],
                    r["k"],
                    f"{r['v0_abs']:.5f}",
                    f"{r['vge1_abs']:.5f}",
                    f"{r['v_strat_tri']:.5f}",
                    f"{r['top_cs']:.5f}",
                    f"{r['max_phys_all']:.5f}",
                    f"{r['max_phys_nz']:.5f}",
                    f"{r['delta_x0_0']:.5f}",
                    f"{r['delta_x0_1']:.5f}",
                    f"{r['single_win_f1a_diff']:.5f}",
                ]
                for r in a1["bsub2_rows"]
            ],
        )
    )
    print(
        f"BalPhys(B={a1['bal_b']}, W={a1['bal_n_words']}): max_all={a1['bal_max_phys_all']:.5f} | "
        f"max_nz={a1['bal_max_phys_nz']:.5f} | x0=0/1={a1['bal_delta_x0_0']:.5f}/{a1['bal_delta_x0_1']:.5f} | "
        f"F5(B={a1['f5_b']}): v_tri={a1['f5_v_strat_tri']:.5f}, nz={a1['f5_max_phys_nz']:.5f}"
    )
    print(
        _format_table(
            ["B", "k", "D_top", "D_top*2^k", "max_phys", "L1_ker", "CS_dyad", "E_ET", "top_cs", "M_max", "top_E%"],
            [
                [
                    r["b"],
                    r["k"],
                    f"{r['d_top']:.5f}",
                    f"{r['d_top_box']:.5f}",
                    f"{r['max_phys_all']:.5f}",
                    f"{r['l1_ker']:.5f}",
                    f"{r['cs_dyad']:.5f}",
                    f"{r['e_et']:.5f}",
                    f"{r['top_cs']:.5f}",
                    f"{r['m_max']:.5f}",
                    f"{100.0 * r['top_shell_share']:.2f}%",
                ]
                for r in a2["rows"]
            ],
        )
    )
    print(
        f"BalDisc(B={a2['bal_b']}): D*2^k={a2['bal_d_top_box']:.5f} | L1_ker={a2['bal_l1_ker']:.5f} | "
        f"CS_dyad={a2['bal_cs_dyad']:.5f} | top_cs={a2['bal_top_cs']:.5f} | M_max={a2['bal_m_max']:.5f}"
    )
    print(
        _format_table(
            ["map", "early", "max_ex", "surv@2B", "obs/exp", "fano8", "min_gap", "max_v2", "def/margin", "surv@8B"],
            [
                [
                    name,
                    row["early_stops"],
                    row["max_exit_t"],
                    row["l2b_surv"],
                    f"{row['l2b_obs_over_exp']:.4f}",
                    f"{row['l2b_fano_8']:.4f}",
                    row["l2b_min_gap"],
                    row["l2b_max_v2"],
                    f"{row['l2b_defect_margin']:.5f}",
                    row["last_surv"],
                ]
                for name, row in a3["system_rows"].items()
            ],
        )
    )
    print(
        f"3x+1@B={a3['census_b_max']}: surv@2B={a3['last_3p1_l2b_surv']} (obs/exp={a3['last_3p1_l2b_obs_over_exp']:.4f}, "
        f"fano={a3['last_3p1_l2b_fano']:.4f}, min_gap={a3['last_3p1_l2b_min_gap']}, "
        f"max_v2={a3['last_3p1_l2b_max_v2']}, surv@8B={a3['last_3p1_l8b_surv']}) | "
        f"F1a_early_sep={a3['f1a_early_stop_sep']}"
    )
    print(
        f"Foil26: bare={a4['bare_verdict']}(killed={a4['bare_killed_count']}), "
        f"anchored={a4['anchored_verdict']}(killed={a4['anchored_killed_count']}), "
        f"per_only(bare/anch)={a4['bare_per_only']}/{a4['anchored_per_only']}"
    )
    print(
        _format_table(
            ["map", "np(2B..8B)", "bare_pass", "anch_pass"],
            [
                [r["system"], r["np_counts"], r["bare_np_pass"], r["anchored_np_pass"]]
                for r in a4["nonperiodic_rows"]
            ],
        )
    )


def _fmt_opt(val: object, fmt: str = ".5f") -> str:
    return "-" if val is None else format(val, fmt)


def _print_lab_toeplitz_sieve_slice(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Selberg-Lambda^2 Toeplitz, Montgomery Large Sieve, & Two-Horizon v-Slice Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1="
        f"{a1['maj_viols']}/{a1['spec_id_viols']}/{a1['toep_maj_viols']}/{a1['toep_solve_viols']}/"
        f"{a1['toep_expect_viols']}/{a1['toep_phi0_viols']}/{a1['toep_refl_viols']}/{a1['bal_viols']}/{a1['f5_viols']}, "
        f"a2={a2['alg_viols']}/{a2['ls_viols']}/{a2['mod3_odd_viols']}, "
        f"a3={a3['prefix_div_viols']}/{a3['u_even_viols']}/{a3['affine_viols']}/"
        f"{a3['cons_viols']}/{a3['refl_viols']}/{a3['bilin_fft_viols']}/{a3['parseval_viols']}, "
        f"a4={a4['foil_div_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["B", "k", "top_cs", "V_oddL1", "V_sgn_max", "F_oddL1", "q*", "F_q4_sgn", "ToepR", "Sel_x1", "Sel_odd", "True_odd"],
            [
                [
                    r["b"],
                    r["k"],
                    f"{r['top_cs']:.5f}",
                    f"{r['v_odd_l1']:.5f}",
                    f"{r['v_signed_worst']:.5f}",
                    f"{r['f_odd_l1']:.5f}",
                    r["f_q_best"],
                    f"{r['f_signed_q4']:.5f}",
                    _fmt_opt(r["toep_r"], "d"),
                    _fmt_opt(r["toep_x1"]),
                    _fmt_opt(r["toep_odd"]),
                    _fmt_opt(r["toep_true"]),
                ]
                for r in a1["rows"]
            ],
        )
    )
    print(
        f"BalMaj(B={a1['bal_b']}): V_oddL1={a1['bal_v_odd_l1']:.5f} | V_sgn={a1['bal_v_signed_worst']:.5f} | "
        f"F_oddL1={a1['bal_f_odd_l1']:.5f} | Toep(B={a1['bal_toep_b']},R={a1['bal_toep_r']})="
        f"{a1['bal_toep_selberg']:.5f}(true={a1['bal_toep_true']:.5f}) | "
        f"F5(B={a1['f5_b']}): V_oddL1={a1['f5_v_odd_l1']:.5f}, Toep_odd={a1['f5_toep_odd']:.5f}"
    )
    print(
        _format_table(
            ["map", "mod3_odd", "surv@2B", "seed_chi2", "max_p_chi2", "MV/N", "Gal/N", "end_chi2", "occ3/9/27", "surv@8B"],
            [
                [
                    name,
                    row["exp_mod3"],
                    row["l2b_surv"],
                    f"{row['seed_chi2_df']:.4f}",
                    f"{row['seed_max_p_chi2']:.3f}@{row['seed_max_p']}",
                    f"{row['seed_mv_ratio']:.4f}",
                    f"{row['seed_gal_ratio']:.4f}",
                    f"{row['end_chi2_df']:.4f}",
                    f"{row['occ_3']}/{row['occ_9']}/{row['occ_27']}",
                    row["l8b_surv"],
                ]
                for name, row in a2["system_rows"].items()
            ],
        )
    )
    print(
        f"LS_3x+1@B={a2['census_b_max']}(Q={a2['max_prime']}): surv@2B={a2['last_l2b_surv']} | "
        f"seed_chi2={a2['last_seed_chi2_df']:.4f} | max_p={a2['last_seed_max_p_chi2']:.3f} | "
        f"MV/N={a2['last_seed_mv_ratio']:.4f} | end_chi2={a2['last_end_chi2_df']:.4f}"
    )
    print(
        _format_table(
            ["(B,K)", "surv", "mean_s", "empty%", "maxN@v", "v0/v1/v-2", "Fano", "y0_col", "L1/mean", "cross_m", "v2=0%"],
            [
                [
                    f"({r['b']},{r['k']})",
                    r["total_surv"],
                    f"{r['mean_s']:.4f}",
                    f"{100.0 * r['empty_frac']:.1f}%",
                    f"{r['max_n']}@{r['argmax_v']}",
                    f"{r['n_v0']}/{r['n_v1']}/{r['n_v_neg1']}",
                    f"{r['fano']:.4f}",
                    r["y0_coll"],
                    f"{r['l1_over_mean']:.3f}",
                    f"{r['cross_m']:.4f}",
                    f"{100.0 * r['v2_0_share']:.1f}%",
                ]
                for r in a3["rows"]
            ],
        )
    )
    print(
        f"Foil26: bare={a4['bare_verdict']}(killed={a4['bare_killed_count']}), "
        f"unit={a4['unit_verdict']}(killed={a4['unit_killed_count']}), "
        f"per_only(bare/unit)={a4['bare_per_only']}/{a4['unit_per_only']}"
    )
    print(
        _format_table(
            ["map", "np(2B..8B)", "bare_pass", "unit_pass"],
            [
                [r["system"], r["np_counts"], r["bare_np_pass"], r["unit_np_pass"]]
                for r in a4["nonperiodic_rows"]
            ],
        )
    )


def _print_lab_saddle_gowers_ultrametric(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Saddle-Circle Fixed-Hamming, Gowers U^3 Quadratic, & 2-Adic Ultrametric Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1={a1['parseval_viols']}/{a1['slice_phys_viols']}/"
        f"{a1['mersenne_viols']}/{a1['refl_viols']}/{a1['maj_viols']}/{a1['toep_maj_viols']}/{a1['f5_viols']}, "
        f"a2={a2['alg_viols']}/{a2['eplus_fft_viols']}/{a2['u3_fft_viols']}/{a2['ap3_fft_viols']}/{a2['mono_viols']}, "
        f"a3={a3['alg_viols']}/{a3['split_viols']}/{a3['diff_law_viols']}/{a3['even_margin_viols']}/"
        f"{a3['neg_c_ca_viols']}/{a3['s01_a3_viols']}, a4={a4['foil_div_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["B", "k", "m0", "top_cs", "V_oddL1", "V_sgn_max", "F_oddL1", "q*", "ToepOdd", "TrueOdd", "cxl_3^m", "cxl_odd"],
            [
                [
                    r["b"],
                    r["k"],
                    r["m0"],
                    f"{r['top_cs']:.5f}",
                    f"{r['v_odd_l1']:.5f}",
                    f"{r['v_sgn_worst']:.5f}",
                    f"{r['f_odd_l1']:.5f}",
                    r["f_q_best"],
                    _fmt_opt(r["toep_odd"]),
                    _fmt_opt(r["toep_true"]),
                    f"{r['r_pow_cancel']:.4f}",
                    f"{r['mean_odd_cancel']:.4f}",
                ]
                for r in a1["rows"]
            ],
        )
    )
    print(
        f"F5_Hamming(B=10): V_oddL1={a1['f5_v_odd_l1']:.5f}, Toep_odd={a1['f5_toep_odd']:.5f}"
    )
    print(
        _format_table(
            ["map", "surv@2B", "U2/U1", "U3/U2", "cen_U2", "ap3_cyc", "ap3_int", "quad_Weyl", "a*"],
            [
                [
                    name,
                    row["n_surv"],
                    f"{row['u2_over_u1']:.4f}",
                    f"{row['u3_over_u2']:.4f}",
                    f"{row['centred_u2_bias']:.4f}",
                    f"{row['ap3_cyc_ratio']:.3f}",
                    f"{row['ap3_int_ratio']:.3f}",
                    f"{row['max_quad_weyl_bias']:.4f}",
                    row["argmax_quad_a"],
                ]
                for name, row in a2["system_rows"].items()
            ],
        )
    )
    print(
        f"Gowers_3x+1(B={a2['census_b_max']}, direct_B={a2['direct_b']}): "
        f"surv={a2['last_l2b_surv']} | U2/U1={a2['last_u2_over_u1']:.4f} | "
        f"U3/U2={a2['last_u3_over_u2']:.4f} | cen_U2={a2['last_centred_u2_bias']:.4f} | "
        f"cen_U3={a2['direct_centred_u3_bias']:.4f} | quad_Weyl={a2['last_quad_weyl_bias']:.4f}"
    )
    print(
        _format_table(
            ["map", "surv@2B", "s1_pairs", "s2_pairs", "ca_pairs", "mean_v2", "R2_2adic", "R2_arch", "min_gap/avg"],
            [
                [
                    name,
                    row["n_surv"],
                    row["s1_pairs"],
                    row["s2_pairs"],
                    row["carry_assisted"],
                    f"{row['mean_v2']:.3f}",
                    f"{row['riesz_2adic']:.4f}",
                    f"{row['riesz_arch']:.4f}",
                    f"{row['min_gap_ratio']:.4f}",
                ]
                for name, row in a3["system_rows"].items()
            ],
        )
    )
    print(
        f"Ultrametric_3x+1@B={a3['census_b_max']}: pairs={a3['last_n_pairs']} | "
        f"mean_v2={a3['last_mean_v2']:.3f} | R2_2adic={a3['last_riesz_2adic']:.4f} | "
        f"R2_arch={a3['last_riesz_arch']:.4f} | min_gap/avg={a3['last_min_gap_ratio']:.4f}"
    )
    print(
        f"Foil26: bare={a4['bare_verdict']}(killed={a4['bare_killed_count']}), "
        f"unit={a4['unit_verdict']}(killed={a4['unit_killed_count']}), "
        f"per_only(bare/unit)={a4['bare_per_only']}/{a4['unit_per_only']}"
    )
    print(
        _format_table(
            ["map", "np(2B..8B)", "bare_pass", "unit_pass"],
            [
                [r["system"], r["np_counts"], r["bare_np_pass"], r["unit_np_pass"]]
                for r in a4["nonperiodic_rows"]
            ],
        )
    )


def _print_lab_target_benford_circuit(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Target-Shell Conductor, Benford-Furstenberg, & Kappa-Circuit LTE Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1={a1['low_cond_viols']}/{a1['iv_viols']}/"
        f"{a1['shift_viols']}/{a1['conj_viols']}/{a1['parseval_viols']}/{a1['f1a_im_viols']}/"
        f"{a1['f1a_re_viols']}/{a1['f5_viols']}, "
        f"a2={a2['drift_id_viols']}/{a2['drift_sign_viols']}/{a2['foliation_viols']}/{a2['benford_base_viols']}, "
        f"a3={a3['cofactor_odd_viols']}/{a3['coupling_viols']}/{a3['sign_viols']}/{a3['telescope_viols']}/"
        f"{a3['lte_odd_s_viols']}/{a3['lte_even_s_viols']}/{a3['foil2_v3_zero_viols']}, a4={a4['foil_tel_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["B", "L", "gap", "surv+", "surv-", "main", "tgt_CS/mn", "tgt_L1/mn", "cram_CS/mn", "sgn/mn", "f1a_gap/mn", "im_share"],
            [
                [
                    r["b"],
                    r["l"],
                    r["gap"],
                    r["surv_pos"],
                    r["surv_neg"],
                    f"{r['main']:.5f}",
                    f"{r['tgt_cs_ratio']:.4f}",
                    f"{r['tgt_l1_ratio']:.4f}",
                    f"{r['cram_cs_ratio']:.4f}",
                    f"{r['signed_ratio']:.4f}",
                    f"{r['f1a_gap_ratio']:.4f}",
                    f"{r['im_share']:.4f}",
                ]
                for r in a1["rows"]
            ],
        )
    )
    print(
        f"F5_Target(5,10): surv={a1['f5_surv_pos']}, tgt_CS/mn={a1['f5_tgt_cs_ratio']:.4f} | "
        f"B5_growth={a1['b5_growth_ratios']}"
    )
    print(
        _format_table(
            ["map", "surv@2B", "D_unif_L", "D_benf_L", "Birk_d1", "mean_drift", "max_drift"],
            [
                [
                    name,
                    row["surv"],
                    f"{row['d_unif_l']:.4f}",
                    f"{row['d_benf_l']:.4f}",
                    f"{row['mean_birkhoff_d1']:.4f}",
                    f"{row['mean_drift_l']:.5f}",
                    f"{row['max_drift_l']:.5f}",
                ]
                for name, row in a2["system_rows"].items()
            ],
        )
    )
    print(
        f"Benford_3x+1@B={a2['last_b']}: surv={a2['last_surv']} | D_benf_0={a2['last_d_benf_0']:.4f} | "
        f"D_benf_L={a2['last_d_benf_l']:.4f} | D_unif_L={a2['last_d_unif_l']:.4f} | "
        f"Birk_d1={a2['last_mean_birkhoff_d1']:.4f} | max_drift={a2['last_max_drift_l']:.5f}"
    )
    print(
        _format_table(
            ["map", "surv@2B", "mean_k", "max_k", "v3+_frac", "min_log2_q", "mean_lambda"],
            [
                [
                    name,
                    row["surv"],
                    f"{row['mean_kappa']:.3f}",
                    row["max_kappa"],
                    f"{row['v3_pos_frac']:.4f}",
                    f"{row['min_log2_q']:.3f}",
                    f"{row['mean_excess_lambda']:.5f}",
                ]
                for name, row in a3["system_rows"].items()
            ],
        )
    )
    print(
        f"Circuit_3x+1@B={a3['last_b']}: surv={a3['last_surv']} | mean_k={a3['last_mean_kappa']:.3f} | "
        f"max_k={a3['last_max_kappa']} | even_s={a3['last_even_s_frac']:.4f} | "
        f"v3+={a3['last_v3_pos_frac']:.4f} | min_log2_q={a3['last_min_log2_q']:.3f} | "
        f"max_lam={a3['last_max_excess_lambda']:.5f}"
    )
    print(
        f"Foil26: bare={a4['bare_verdict']}(killed={a4['bare_killed_count']}), "
        f"unit={a4['unit_verdict']}(killed={a4['unit_killed_count']}), "
        f"per_only(bare/unit)={a4['bare_per_only']}/{a4['unit_per_only']}"
    )
    print(
        _format_table(
            ["map", "np(2B..8B)", "bare_pass", "unit_pass"],
            [
                [r["system"], r["np_counts"], r["bare_np_pass"], r["unit_np_pass"]]
                for r in a4["nonperiodic_rows"]
            ],
        )
    )


def _print_lab_mahler_incidence_syracuse(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab 2-Adic Mahler / KKL, 2D Bipartite Incidence, & Syracuse Renewal Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1="
        f"{a1['series_viols']}/{a1['scale_viols']}/{a1['flip_viols']}/{a1['flip_v2_viols']}/"
        f"{a1['mahler_recon_viols']}/{a1['parseval_viols']}/{a1['inf_id_viols']}/{a1['poincare_viols']}, "
        f"a2={a2['prefix_zero_viols']}/{a2['affine_step_viols']}/{a2['trace_viols']}/"
        f"{a2['rect_id_viols']}/{a2['gram_ref_viols']}, "
        f"a3={a3['syr_eq_viols']}/{a3['headroom_viols']}/{a3['overshoot_viols']}/{a3['mod3_lock_viols']}, "
        f"a4={a4['foil_syr_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["map", "N", "v2(a1)", "mean_lo", "mean_hi", "min_hi", "min_amice"],
            [
                [
                    r["system"],
                    r["n_terms"],
                    r["v2_a1"],
                    f"{r['mean_v2_lo']:.3f}",
                    f"{r['mean_v2_hi']:.3f}",
                    r["min_v2_hi"],
                    f"{r['min_amice_ratio']:.5f}",
                ]
                for r in a1["mahler_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "L", "surv", "normI", "poinc", "LSB_inf", "MSB_inf", "MSB/LSB", "Stab0.5", "Stab0.9", "W<=2"],
            [
                [
                    r["b"],
                    r["l"],
                    r["surv"],
                    f"{r['norm_total_inf']:.3f}",
                    f"{r['poincare_ratio']:.3f}",
                    f"{r['lsb_inf']:.5f}",
                    f"{r['msb_inf']:.5f}",
                    f"{r['msb_over_lsb']:.3f}",
                    f"{r['stab_05']:.4f}",
                    f"{r['stab_09']:.4f}",
                    f"{r['low_deg_w2']:.4f}",
                ]
                for r in a1["rows"]
            ],
        )
    )
    print(
        _format_table(
            [f"map@{a1['cmp_b']}", "surv", "normI", "LSB_inf", "MSB_inf", "MSB/LSB", "Stab0.5", "Stab0.9", "W<=2"],
            [
                [
                    name,
                    row["surv"],
                    f"{row['norm_total_inf']:.3f}",
                    f"{row['lsb_inf']:.5f}",
                    f"{row['msb_inf']:.5f}",
                    f"{row['msb_over_lsb']:.3f}",
                    f"{row['stab_05']:.4f}",
                    f"{row['stab_09']:.4f}",
                    f"{row['low_deg_w2']:.4f}",
                ]
                for name, row in a1["system_rows"].items()
            ],
        )
    )
    print(
        _format_table(
            ["B", "k", "N_H", "N_act", "surv", "sig1", "sig2", "sig2/sig1", "srank", "rect", "rect_exc", "m_sh"],
            [
                [
                    r["b"],
                    r["k"],
                    r["n_h"],
                    r["n_act"],
                    r["surv"],
                    f"{r['sigma_1']:.3f}",
                    f"{r['sigma_2']:.3f}",
                    f"{r['gap_ratio']:.4f}",
                    f"{r['stable_rank']:.3f}",
                    r["rect_count"],
                    f"{r['rect_excess']:.2f}",
                    f"{r['max_m_share']:.3f}",
                ]
                for r in a2["bal_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B_top", "k", "sig2/sig1", "srank", "rect", "rect_exc", "||M+-M-||/||M+||"],
            [
                [
                    r["b"],
                    r["k"],
                    f"{r['gap_ratio']:.4f}",
                    f"{r['stable_rank']:.3f}",
                    r["rect_count"],
                    f"{r['rect_excess']:.2f}",
                    f"{d['diff_ratio']:.4f}" if d is not None else "n/a",
                ]
                for r, d in zip(
                    a2["top_rows"],
                    list(a2["f1a_diff_rows"]) + [None] * max(0, len(a2["top_rows"]) - len(a2["f1a_diff_rows"])),
                )
            ],
        )
    )
    print(
        _format_table(
            [f"map@{a2['cmp_b']}", "surv", "sig1", "sig2", "sig2/sig1", "srank", "rect", "rect_exc"],
            [
                [
                    name,
                    row["surv"],
                    f"{row['sigma_1']:.3f}",
                    f"{row['sigma_2']:.3f}",
                    f"{row['gap_ratio']:.4f}",
                    f"{row['stable_rank']:.3f}",
                    row["rect_count"],
                    f"{row['rect_excess']:.2f}",
                ]
                for name, row in a2["system_rows"].items()
            ],
        )
    )
    print(
        _format_table(
            ["B", "surv", "mean_a", "max_a", "lag1", "mean_tau", "over", "max_ov", "min_log", "tv9", "chi27"],
            [
                [
                    r["b"],
                    r["surv"],
                    f"{r['mean_val']:.4f}",
                    r["max_val"],
                    f"{r['lag1_corr']:.4f}",
                    f"{r['mean_tau_r']:.3f}",
                    f"{r['mean_overshoot']:.4f}",
                    r["max_overshoot"],
                    f"{r['min_log_margin']:.4f}",
                    f"{r['tv_mod9']:.4f}",
                    f"{r['chi2_df_mod27']:.3f}",
                ]
                for r in a3["rows"]
            ],
        )
    )
    print(
        _format_table(
            [f"map@{a3['cmp_b']}", "surv", "mean_a", "lag1", "over", "mod3_div", "tv9", "chi27"],
            [
                [
                    name,
                    row["surv"],
                    f"{row['mean_val']:.4f}",
                    f"{row['lag1_corr']:.4f}",
                    f"{row['mean_overshoot']:.4f}",
                    f"{row['mod3_div_frac']:.4f}",
                    f"{row['tv_mod9']:.4f}",
                    f"{row['chi2_df_mod27']:.3f}",
                ]
                for name, row in a3["system_rows"].items()
            ],
        )
    )
    print(
        f"Foil26: bare={a4['bare_verdict']}(killed={a4['bare_killed_count']}), "
        f"unit={a4['unit_verdict']}(killed={a4['unit_killed_count']}), "
        f"per_only(bare/unit)={a4['bare_per_only']}/{a4['unit_per_only']}"
    )
    print(
        _format_table(
            ["map", "np(2B..8B)", "bare_pass", "unit_pass"],
            [
                [r["system"], r["np_counts"], r["bare_np_pass"], r["unit_np_pass"]]
                for r in a4["nonperiodic_rows"]
            ],
        )
    )


def register_lab_sprint_c_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register post-DE-0235 Wall 1 sprint CLI commands onto `cbr.py lab`."""
    p_ren = lab_sub.add_parser(
        "renorm-discrepancy",
        help="Run v_3-renorm peeling, dyadic Erdos-Turan discrepancy, & stopping/repulsion sprint",
    )
    p_ren.add_argument("--max-bits", type=int, default=14)
    p_ren.add_argument("--max-ballot-bits", type=int, default=12)
    p_ren.add_argument("--max-census-bits", type=int, default=14)
    p_ren.add_argument("--max-foil-bits", type=int, default=12)
    p_ren.add_argument("--seed", type=int, default=20261219)
    p_ren.add_argument("--json", action="store_true")

    p_tss = lab_sub.add_parser(
        "toeplitz-sieve-slice",
        help="Run Selberg-Lambda^2 Toeplitz, Montgomery Large Sieve, & two-horizon v-slice sprint",
    )
    p_tss.add_argument("--max-bits", type=int, default=14)
    p_tss.add_argument("--max-toeplitz-bits", type=int, default=10)
    p_tss.add_argument("--max-ballot-bits", type=int, default=12)
    p_tss.add_argument("--max-census-bits", type=int, default=14)
    p_tss.add_argument("--max-prime", type=int, default=53)
    p_tss.add_argument("--max-vslice-k", type=int, default=12)
    p_tss.add_argument("--max-foil-bits", type=int, default=12)
    p_tss.add_argument("--seed", type=int, default=20261219)
    p_tss.add_argument("--json", action="store_true")

    p_sgu = lab_sub.add_parser(
        "saddle-gowers-ultrametric",
        help="Run saddle-circle fixed-Hamming, Gowers U^3 quadratic, & 2-adic ultrametric sprint",
    )
    p_sgu.add_argument("--max-bits", type=int, default=12)
    p_sgu.add_argument("--max-toeplitz-bits", type=int, default=10)
    p_sgu.add_argument("--max-census-bits", type=int, default=14)
    p_sgu.add_argument("--max-direct-u3-bits", type=int, default=8)
    p_sgu.add_argument("--max-foil-bits", type=int, default=12)
    p_sgu.add_argument("--seed", type=int, default=20261219)
    p_sgu.add_argument("--json", action="store_true")

    p_tbc = lab_sub.add_parser(
        "target-benford-circuit",
        help="Run multi-horizon target-shell, Benford-Furstenberg, & kappa-circuit LTE sprint",
    )
    p_tbc.add_argument("--max-horizon-l", type=int, default=14)
    p_tbc.add_argument("--max-bits", type=int, default=14)
    p_tbc.add_argument("--max-foil-bits", type=int, default=12)
    p_tbc.add_argument("--seed", type=int, default=20261219)
    p_tbc.add_argument("--json", action="store_true")

    p_mis = lab_sub.add_parser(
        "mahler-incidence-syracuse",
        help="Run 2-adic Mahler/KKL, 2D bipartite incidence, & Syracuse renewal sprint",
    )
    p_mis.add_argument("--max-bits", type=int, default=14)
    p_mis.add_argument("--max-mahler-k", type=int, default=8)
    p_mis.add_argument("--max-foil-bits", type=int, default=12)
    p_mis.add_argument("--seed", type=int, default=20261219)
    p_mis.add_argument("--json", action="store_true")


def dispatch_lab_sprint_c_command(args: argparse.Namespace) -> bool:
    """Execute sprint batch C command if matched, returning True if handled."""
    if args.lab_command == "renorm-discrepancy":
        cfg = RenormDiscrepancyConfig(
            max_bits=args.max_bits,
            max_ballot_bits=args.max_ballot_bits,
            max_census_bits=args.max_census_bits,
            max_foil_bits=args.max_foil_bits,
            seed=args.seed,
        )
        emit_output(RenormDiscrepancyProbe().run(cfg).to_dict(), args.json, _print_lab_renorm_discrepancy)
        return True
    if args.lab_command == "toeplitz-sieve-slice":
        cfg = ToeplitzSieveSliceConfig(
            max_bits=args.max_bits,
            max_toeplitz_bits=args.max_toeplitz_bits,
            max_ballot_bits=args.max_ballot_bits,
            max_census_bits=args.max_census_bits,
            max_prime=args.max_prime,
            max_vslice_k=args.max_vslice_k,
            max_foil_bits=args.max_foil_bits,
            seed=args.seed,
        )
        emit_output(ToeplitzSieveSliceProbe().run(cfg).to_dict(), args.json, _print_lab_toeplitz_sieve_slice)
        return True
    if args.lab_command == "saddle-gowers-ultrametric":
        cfg = SaddleGowersUltrametricConfig(
            max_bits=args.max_bits,
            max_toeplitz_bits=args.max_toeplitz_bits,
            max_census_bits=args.max_census_bits,
            max_direct_u3_bits=args.max_direct_u3_bits,
            max_foil_bits=args.max_foil_bits,
            seed=args.seed,
        )
        emit_output(
            SaddleGowersUltrametricProbe().run(cfg).to_dict(),
            args.json,
            _print_lab_saddle_gowers_ultrametric,
        )
        return True
    if args.lab_command == "target-benford-circuit":
        cfg = TargetBenfordCircuitConfig(
            max_horizon_l=args.max_horizon_l,
            max_bits=args.max_bits,
            max_foil_bits=args.max_foil_bits,
            seed=args.seed,
        )
        emit_output(
            TargetBenfordCircuitProbe().run(cfg).to_dict(),
            args.json,
            _print_lab_target_benford_circuit,
        )
        return True
    if args.lab_command == "mahler-incidence-syracuse":
        cfg = MahlerIncidenceSyracuseConfig(
            max_bits=args.max_bits,
            max_mahler_k=args.max_mahler_k,
            max_foil_bits=args.max_foil_bits,
            seed=args.seed,
        )
        emit_output(
            MahlerIncidenceSyracuseProbe().run(cfg).to_dict(),
            args.json,
            _print_lab_mahler_incidence_syracuse,
        )
        return True
    return False


# APAF Bioinformatics | cli_lab_sprints_c.py | Approved | 2026-12-19
