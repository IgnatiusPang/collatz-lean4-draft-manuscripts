"""Wall 1 Lab post-L2 zero-Lean sprint CLI subcommands (DE-0227 to DE-0232)."""

from __future__ import annotations

import argparse
from typing import Dict

from .cli_framework import emit_output, format_table as _format_table
from .wall1_lab import (
    AffineSpectralShmerkinConfig,
    AffineSpectralShmerkinProbe,
    OrbitPostnikovBernsteinConfig,
    OrbitPostnikovBernsteinProbe,
    PeelingMellinShadowConfig,
    PeelingMellinShadowProbe,
    SignedMellinModPBackwardConfig,
    SignedMellinModPBackwardProbe,
    SobolevSumProductReturnConfig,
    SobolevSumProductReturnProbe,
    V3LyapunovSyracuseConfig,
    V3LyapunovSyracuseProbe,
    VdcVanderputPercolationConfig,
    VdcVanderputPercolationProbe,
)


def _print_lab_orbit_postnikov(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Closed 3-Power Orbit, Postnikov Holder, Ballot 3-Adic Mellin, & Bernstein Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1_id/tele/maj={metrics['a1_id_viols']}/"
        f"{metrics['a1_tele_viols']}/{metrics['a1_majorant_viols']}, "
        f"a2_lin/quad/hw={metrics['a2_linear_viols']}/{metrics['a2_quad_viols']}/"
        f"{metrics['a2_holder_worse_viols']}, "
        f"a3_mult/l2/conj={metrics['a3_mult_viols']}/{metrics['a3_l2_viols']}/{metrics['a3_conj_viols']}, "
        f"a4_bern/eq={metrics['a4_bern_viols']}/{metrics['a4_eq_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"step_ratio(M=B/2B)={metrics['last_m1_step_ratio']}/{metrics['last_m2_step_ratio']} (rho={metrics['rho']}) | "
        f"del0(all/div3/cop3)={metrics['last_del0_ratio']}/{metrics['last_del0_div3']}/{metrics['last_del0_cop3']} | "
        f"ge1_max={metrics['last_del_ge1_max']} | orb_cxl(2B)={metrics['last_m2_abs_cxl']} | "
        f"fejer_d1(0.01)={metrics['last_fejer_d1_01']}"
    )
    print(
        f"Postnikov(|Ck|/Nw)={metrics['last_max_ck_norm']} | top_d/CS={metrics['last_abs_dtop_over_cs']} | "
        f"Holder(q2/infL1)={metrics['last_q2_over_cs']}/{metrics['last_linf_l1_over_cs']} | "
        f"Ballot3(amp/s4top/cs3)={metrics['last_spike_amp']}/{metrics['last_s4_top_sh']}/{metrics['last_cs3_over_main']}x | "
        f"merges={metrics['total_merges']} | surv(3x+1/3x-1/3x+5)={metrics['last_surv_3p1']}/"
        f"{metrics['last_surv_3m1']}/{metrics['last_surv_3p5']} | "
        f"mh5B={metrics['last_mh_surv_3p1']} | foil24={metrics['foil_gate_24_verdict']}"
        f"(killed={metrics['foil_gate_24_killed_count']}) | foil2_sep={metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["B", "M", "step_r", "flux", "del_orb", "|orb_cxl|", "del0", "div3", "cop3", "ge1_max"],
            [
                [
                    r["B"],
                    r["M"],
                    r["step_ratio"],
                    r["flux_over_eprev"],
                    r["del_orb_over_eprev"],
                    r["abs_orb_cxl"],
                    r["del0_ratio"],
                    r["del0_div3"],
                    r["del0_cop3"],
                    r["del_ge1_max_abs"],
                ]
                for r in a1["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "k", "j_l/q", "|Ck|/Nw", "|dtop|/CS", "q2/CS", "q4/CS", "LinfL1/CS", "L1Linf/CS"],
            [
                [
                    r["B"],
                    r["k"],
                    f"{r['j_lin']}/{r['j_quad']}",
                    r["max_ck_norm"],
                    r["abs_dtop_over_cs"],
                    r["q2_over_cs"],
                    r["q4_over_cs"],
                    r["linf_l1_over_cs"],
                    r["l1_linf_over_cs"],
                ]
                for r in a2["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["L", "m", "|C|", "mult", "avg_L2", "amp_2^(L-2)", "fp_im", "fm_im", "s4_top", "cs3/main"],
            [
                [
                    r["L"],
                    r["m"],
                    r["card_c"],
                    r["max_mult"],
                    f"{r['avg_unit_l2']:.3e}",
                    r["spike_amp"],
                    r["fp_imag"],
                    r["fm_imag"],
                    r["s4_top_sh"],
                    f"{r['cs3_over_main']}x",
                ]
                for r in a3["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "L", "map", "surv", "distinct_y", "merges", "min_x_gap"],
            [
                [r["B"], r["L"], r["map"], r["surv"], r["distinct_y"], r["merges"], r["min_x_gap"]]
                for r in (a4["shell_rows"] + a4["mh_rows"])
            ],
        )
    )

def _print_lab_v3_syracuse(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab v3-Lyapunov, Binomial-Markov Shell, Syracuse-Time Mellin, & Dual abc Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1_ge1/j0/tot={metrics['a1_ge1_viols']}/"
        f"{metrics['a1_j0_id_viols']}/{metrics['a1_total_viols']}, "
        f"a2_id/sec={metrics['a2_shell_id_viols']}/{metrics['a2_sector_viols']}, "
        f"a3_dp/p/c={metrics['a3_dp_viols']}/{metrics['a3_parseval_viols']}/{metrics['a3_conj_viols']}, "
        f"a4_q/cp={metrics['a4_quot_viols']}/{metrics['a4_coprime_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"V3_half(step/c_rate/tele_j0/net_flux)={metrics['last_half_step_ratio']}/{metrics['last_half_c_rate']}/"
        f"{metrics['last_half_w_tele_over_j0']}/{metrics['last_half_net_flux_over_v']} | "
        f"V3_third(step/c)={metrics['last_third_step_ratio']}/{metrics['last_third_c_rate']} | "
        f"foil2_sep={metrics['foil2_separated']}"
    )
    print(
        f"BinomShell(cs_over_W={metrics['last_cs_binom_over_w']}, |d|/cs={metrics['last_abs_signed_over_cs']}, "
        f"pre/post={metrics['last_pre_crit_ratio']}/{metrics['last_post_crit_ratio']}) | "
        f"Syracuse(tao/unif/haar_Linf={metrics['last_tao_linf']}/{metrics['last_bal_unif_linf']}/"
        f"{metrics['last_bal_haar_linf']}, cs3={metrics['last_cs3_tao_main']}/{metrics['last_cs3_unif_main']}/"
        f"{metrics['last_cs3_haar_main']}x) | "
        f"DualABC(3+1/3-1/3+5/F3={metrics['last_max_abc_3p1']}/{metrics['last_max_abc_3m1']}/"
        f"{metrics['last_max_abc_3p5']}/{metrics['last_max_abc_f3']}, "
        f"champ={metrics['last_champ_abc']}@L={metrics['last_champ_l']}) | "
        f"foil24={metrics['foil_gate_24_verdict']}(killed={metrics['foil_gate_24_killed_count']})"
    )
    print(
        _format_table(
            ["B", "k", "lam", "c_rate", "step_r", "tele/j0", "d_j0/cs", "net_flx/V", "k_ceil/B"],
            [
                [
                    r["B"],
                    r["k"],
                    r["lam"],
                    r["c_rate"],
                    r["step_ratio"],
                    r["w_tele_over_j0"],
                    r["delta_j0_cs"],
                    r["net_flux_over_v"],
                    r["k_ceil_over_b"],
                ]
                for r in a1["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "k", "D", "m_c", "cs_b/W", "|d|/cs", "m0_r", "pre_r", "post_r", "pre_imb", "post_imb"],
            [
                [
                    r["B"],
                    r["k"],
                    r["d_max"],
                    r["m_crit"],
                    r["cs_binom_over_w"],
                    r["abs_signed_over_cs"],
                    r["m0_max_ratio"],
                    r["pre_crit_max_ratio"],
                    r["post_crit_max_ratio"],
                    r["pre_crit_sec_imb"],
                    r["post_crit_sec_imb"],
                ]
                for r in a2["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["M", "S_max", "|B_M|", "s_mean", "tao_Linf", "unif_Linf", "haar_Linf", "s4_tao", "s4_haar", "cs3_tao", "cs3_haar"],
            [
                [
                    r["M"],
                    r["S_max"],
                    r["card_bal"],
                    r["s_mean_haar"],
                    r["tao_linf"],
                    r["bal_unif_linf"],
                    r["bal_haar_linf"],
                    r["s4_top_tao"],
                    r["s4_top_haar"],
                    f"{r['cs3_tao_main']}x",
                    f"{r['cs3_haar_main']}x",
                ]
                for r in a3["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "L", "map", "surv", "q+", "q-", "max_q/x0", "mean_abc", "max_abc"],
            [
                [
                    r["B"],
                    r["L"],
                    r["map"],
                    r["surv"],
                    r["q_pos"],
                    r["q_neg"],
                    r["max_q_x0"],
                    r["mean_abc"],
                    r["max_abc"],
                ]
                for r in a4["shell_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "map", "seed", "L*", "m", "q/x0", "abc_q", "exact"],
            [
                [
                    r["B"],
                    r["map"],
                    r["seed"],
                    r["L_star"],
                    r["m_ones"],
                    r["q_over_x0"],
                    r["abc_quality"],
                    r["abc_exact"],
                ]
                for r in a4["champ_rows"]
            ],
        )
    )

def _print_lab_affine_spectral(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Affine-Group Spectral Gap, Postnikov Ladder, Shmerkin L^q, & #564 Mod-3 Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1_blk/fft/ker/ray={metrics['a1_block_viols']}/"
        f"{metrics['a1_fourier_viols']}/{metrics['a1_kernel_viols']}/{metrics['a1_rayleigh_viols']}, "
        f"a2_sgn/ort={metrics['a2_signed_viols']}/{metrics['a2_coset_ortho_viols']}, "
        f"a3_mir/p/m={metrics['a3_mirror_viols']}/{metrics['a3_parseval_viols']}/{metrics['a3_mono_viols']}, "
        f"a4_inc/rst/m3/eq={metrics['a4_v3_inc_viols']}/{metrics['a4_v3_reset_viols']}/"
        f"{metrics['a4_mod3_odd_viols']}/{metrics['a4_exact_eq_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Affine(S={metrics['a1_last_s']},k={metrics['a1_last_k']}: sig2+={metrics['a1_last_sigma_2']}/"
        f"sig2-={metrics['a1_last_sigma_2_minus']}/schur={metrics['a1_last_schur_ub']}/"
        f"thr={metrics['a1_last_thresh_1a']}/unw={metrics['a1_max_unwrap_sig2']}/"
        f"unw_sch={metrics['a1_max_unwrap_schur']}/sg_max={metrics['a1_max_semigroup_gap']}) | "
        f"foil2_sep={metrics['foil2_separated']}"
    )
    print(
        f"Postnikov(j_lin={metrics['a2_last_half_j_lin']}, j*={metrics['a2_last_half_j_star']}, "
        f"l1/main_lin={metrics['a2_last_half_l1_lin']}, quad={metrics['a2_last_half_l1_quad']}, "
        f"top={metrics['a2_last_half_l1_top']}, |d|/m={metrics['a2_last_half_delta_main']}, "
        f"qtr_lin={metrics['a2_last_quarter_l1_lin']}) | "
        f"Shmerkin(cr_inf={metrics['a3_last_cramer_tau_inf']}, cr_pk/int={metrics['a3_last_cramer_peak']}/"
        f"{metrics['a3_last_cramer_int_peak']}, bal_pk/int={metrics['a3_last_ballot_peak']}/"
        f"{metrics['a3_last_ballot_int_peak']}, bdy={metrics['a3_last_ballot_bdy_mass']}) | "
        f"Mod3Foil(24={metrics['foil_gate_24_killed_count']}, 26={metrics['foil_gate_26_killed_count']}, "
        f"g3+1/F3={metrics['a4_last_gamma_3p1']}/{metrics['a4_last_gamma_f3']}, "
        f"v3={metrics['a4_last_mean_v3_3p1']}/{metrics['a4_last_mean_v3_3p13']})"
    )
    print(
        _format_table(
            ["S", "k", "B", "sig2+", "sig2-", "t*", "schur", "act_rat", "thr1a", "beat", "offK", "sg_gap"],
            [
                [
                    r["S"],
                    r["k"],
                    r["B"],
                    r["sigma_2"],
                    r["sigma_2_minus"],
                    r["argmax_t"],
                    r["schur_ub"],
                    r["actual_ratio"],
                    r["thresh_1a"],
                    r["beats_1a"],
                    r["off_diag_k"],
                    r["semigroup_gap"],
                ]
                for r in a1["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "k", "j_q/l", "j*", "|d|/main", "l1/m_q", "l1/m_l", "l1/m_top"],
            [
                [
                    r["B"],
                    r["k"],
                    f"{r['j_quad']}/{r['j_lin']}",
                    r["j_star"],
                    r["delta_over_main"],
                    r["l1_main_quad"],
                    r["l1_main_lin"],
                    r["l1_main_top"],
                ]
                for r in a2["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["L", "k", "|C|", "cr_t2/tinf", "cr_pk/int", "bal_t2/tinf", "bal_pk/int", "bdy_m", "arg_j", "f2_pk"],
            [
                [
                    r["L"],
                    r["k"],
                    r["card_ballot"],
                    f"{r['cramer_tau_2']}/{r['cramer_tau_inf']}",
                    f"{r['cramer_peak']}/{r['cramer_int_peak']}",
                    f"{r['ballot_tau_2']}/{r['ballot_tau_inf']}",
                    f"{r['ballot_peak']}/{r['ballot_int_peak']}",
                    r["ballot_bdy_mass"],
                    r["ballot_argmax_j"],
                    r["foil2_peak"],
                ]
                for r in a3["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "L", "map", "surv", "comp", "gamma_dual", "max_v3", "mean_v3", "mod3"],
            [
                [
                    r["B"],
                    r["L"],
                    r["map"],
                    r["surv"],
                    r["comp_cnt"],
                    r["mean_gamma_dual"],
                    r["max_v3_run"],
                    r["mean_v3_run"],
                    r["odd_mod3"],
                ]
                for r in a4["rows"]
            ],
        )
    )

def _print_lab_modp_backward(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Signed Inter-Shell Mellin, Non-Abelian F_p Walk, #579 Backward Tree, & Dual Carry Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1_flt/fej/lin/cnj={metrics['a1_flat_recon_viols']}/"
        f"{metrics['a1_fejer_recon_viols']}/{metrics['a1_lin_recon_viols']}/{metrics['a1_conj_viols']}, "
        f"a2_cm/trp/st/f1a/div={metrics['a2_comm_viols']}/{metrics['a2_trap_viols']}/"
        f"{metrics['a2_stoch_viols']}/{metrics['a2_f1a_sym_viols']}/{metrics['a2_div_viols']}, "
        f"a3_6th/m4/inv={metrics['a3_top_sixth_viols']}/{metrics['a3_mod4_lock_viols']}/{metrics['a3_inv_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Mellin(B={metrics['a1_last_b']}: flt_sgn={metrics['a1_last_half_flat_signed']}/"
        f"abs={metrics['a1_last_half_flat_abs']}/cxl={metrics['a1_last_half_flat_cancel']}, "
        f"fej_sgn={metrics['a1_last_half_fejer_signed']}, qtr_fej={metrics['a1_last_quarter_fejer_signed']}, "
        f"lin_d={metrics['a1_last_half_lin_disc_scaled']}/maj={metrics['a1_last_half_lin_major_share']}/"
        f"f1a={metrics['a1_last_half_f1a_lin_gap']}) | foil2_sep={metrics['foil2_separated']}"
    )
    print(
        f"ModP(max_sig2={metrics['a2_max_sig2_coprime']}, p|c_sig2={metrics['a2_min_sig2_p_div_c']}, "
        f"tv139={metrics['a2_max_tv_coprime_p139']}, x17_ca={metrics['a2_x17_ca_ratio']}) | "
        f"Upward579(B={a3['last_b']}: dens={metrics['a3_last_dens_3p1']}/{metrics['a3_last_dens_3m1']}/"
        f"{metrics['a3_last_dens_3p13']}, ent/rec={metrics['a3_last_entry_frac_3p1']}/{metrics['a3_last_recirc_frac_3p1']}, "
        f"L*/B={metrics['a3_last_l_up_over_b_3p1']}/{metrics['a3_last_l_up_over_b_3m1']}, max_rat={metrics['a3_max_consec_ratio']}) | "
        f"Dual26(kill={metrics['foil_gate_26_killed_count']}, nonper={metrics['a4_nonper_3p1_cnt']}/"
        f"{metrics['a4_nonper_3m1_cnt']}/{metrics['a4_nonper_3p13_cnt']}, ca={metrics['a4_mean_ca_3p1']}/"
        f"{metrics['a4_mean_ca_3m1']}/{metrics['a4_mean_ca_3p13']})"
    )
    print(
        _format_table(
            ["B", "k", "mode", "Lcut", "flt_sgn", "flt_abs", "flt_cxl", "fej_sgn", "lin_d2k", "maj_sh", "f1a_gap", "f13_gap"],
            [
                [
                    r["B"],
                    r["k"],
                    r["mode_k"],
                    r["l_cut"],
                    r["flat_top_signed_over_main"],
                    r["flat_top_abs_over_main"],
                    r["flat_cancel_ratio"],
                    r["fejer_top_signed_over_main"],
                    r["lin_disc_scaled"],
                    r["lin_major_share"],
                    r["f1a_lin_gap_scaled"],
                    r["f13_lin_gap_scaled"],
                ]
                for r in a1["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["p", "map", "c", "p|c", "sig2_1s", "sig2_2s", "bal_tv", "bal_f_max"],
            [
                [
                    r["p_mod"],
                    r["map"],
                    r["c"],
                    r["p_div_c"],
                    r["sig2_1step"],
                    r["sig2_2step"],
                    r["ballot_tv"],
                    r["ballot_max_fourier"],
                ]
                for r in a2["walk_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "map", "up_cnt", "up_dens", "odd_pre", "ent_blw", "recirc", "branch", "L_up*", "L*/B"],
            [
                [
                    r["B"],
                    r["map"],
                    r["up_cnt"],
                    r["up_density"],
                    r["odd_pre_frac"],
                    r["entry_below_frac"],
                    r["internal_recirc_frac"],
                    r["branching_mean"],
                    r["l_up_star"],
                    r["l_up_star_over_b"],
                ]
                for r in a3["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "L", "map", "np_bal", "np_pass", "pass_fr", "mean_ca", "min_ca"],
            [
                [
                    r["B"],
                    r["L"],
                    r["map"],
                    r["nonper_ballot_cnt"],
                    r["nonper_pass_cnt"],
                    r["nonper_pass_frac"],
                    r["mean_ca_rate"],
                    r["min_ca_rate"],
                ]
                for r in a4["nonper_rows"]
            ],
        )
    )

def _print_lab_sobolev_sumprod(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Archimedean Ruelle-Sobolev, Sum-Product, Krasikov Mod-3^a, & Signed Non-Return Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1_tw/wb/mn/f1a={metrics['a1_twin_id_viols']}/"
        f"{metrics['a1_win_ub_viols']}/{metrics['a1_mono_viols']}/{metrics['a1_f1a_sym_viols']}, "
        f"a2_int/bsg/im/prs={metrics['a2_int_viols']}/{metrics['a2_bsg_viols']}/"
        f"{metrics['a2_imag_viols']}/{metrics['a2_parseval_viols']}, "
        f"a3_id/ret/iso={metrics['a3_return_id_viols']}/{metrics['a3_pos_nonreturn_viols']}/"
        f"{metrics['a3_f1a_mod3_iso_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Sobolev(B={metrics['a1_last_b']}: step={metrics['a1_last_step_ratio_05']}/diag={metrics['a1_last_diag_ub_05']}/"
        f"worst={metrics['a1_last_worst_mult_05']}/mid={metrics['a1_last_mid_mult_05']}/wrap={metrics['a1_last_wrap_mult_05']}, "
        f"ub/main={metrics['a1_last_sob_half_over_main_05']}, orb_step={metrics['a1_last_orb_step_ratio']}/"
        f"orb_diag={metrics['a1_last_orb_diag_ub']}) | foil2_sep={metrics['foil2_separated']}"
    )
    print(
        f"SumProd(B={metrics['a2_last_b']}: sz90={metrics['a2_last_sz90']}, k+/kx={metrics['a2_last_kplus_90']}/"
        f"{metrics['a2_last_kmult_90']}, bsg/Ik={metrics['a2_last_bsg_ik_90']}, clone={metrics['a2_last_clone_90']}, "
        f"min_H={metrics['a2_last_half_min_holder']}, L1Linf={metrics['a2_last_half_l1inf']}) | "
        f"Kras(eig={metrics['a3_perron_3p1']}/{metrics['a3_perron_5x1']}, tv={metrics['a3_last_mod3_tv_3p1']}/"
        f"{metrics['a3_last_mod3_tv_3m1']}, x17_ret={metrics['a3_x17_return_step']}) | "
        f"Foil26={metrics['foil_gate_26_verdict']}(kill={metrics['foil_gate_26_killed_count']}, "
        f"L2B_np={metrics['a4_l2b_nonper_3p1']}/{metrics['a4_l2b_nonper_3m1']}/{metrics['a4_l2b_nonper_3p13']}, "
        f"per_only={metrics['a4_periodic_filter_only']})"
    )
    print(
        _format_table(
            ["B", "stp_0.5", "diag_0.5", "worst_m", "mid_m", "wrap_m", "sob/mn_0.5", "sob/mn_1.0", "orb_stp", "orb_diag"],
            [
                [
                    r["B"],
                    r["step_ratio_05"],
                    r["diag_ub_05"],
                    r["worst_mult_05"],
                    r["mid_mult_05"],
                    r["wrap_mult_05"],
                    r["sob_half_over_main_05"],
                    r["sob_half_over_main_10"],
                    r["orb_step_ratio"],
                    r["orb_diag_ub"],
                ]
                for r in a1["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "k", "mode", "sz90", "k+", "kx", "bsg/Ik", "clone", "H1.25", "H4/3", "H1.5", "H2.0", "L1Linf"],
            [
                [
                    r["B"],
                    r["k"],
                    r["mode_k"],
                    r["sz90"],
                    r["kplus_90"],
                    r["kmult_90"],
                    r["bsg_ik_90"],
                    r["clone_90"],
                    r["phys_125_main"],
                    r["phys_43_main"],
                    r["phys_15_main"],
                    r["phys_20_main"],
                    r["phys_l1inf_main"],
                ]
                for r in a2["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "L", "map", "surv", "nonper", "ret_cnt", "min_def", "perron", "mod3_tv"],
            [
                [
                    r["B"],
                    r["L"],
                    r["map"],
                    r["surv_cnt"],
                    r["nonper_cnt"],
                    r["return_cnt"],
                    r["min_ret_def"],
                    r["perron_eig"],
                    r["mod3_tv"],
                ]
                for r in a3["rows"]
                if int(r["B"]) >= max(10, int(a3["last_b"]) - 2)
            ],
        )
    )
    print(
        _format_table(
            ["B", "mult", "L", "map", "surv", "per", "nonper", "hyp_np", "np_frac"],
            [
                [
                    r["B"],
                    r["mult"],
                    r["L"],
                    r["map"],
                    r["surv_cnt"],
                    r["per_cnt"],
                    r["nonper_cnt"],
                    r["nonper_pass_cnt"],
                    round(float(r["nonper_pass_frac"]), 4),
                ]
                for r in a4["rows"]
                if int(r["B"]) == int(a4["last_b"])
            ],
        )
    )

def _print_lab_vdc_vanderput(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Van der Corput / Type-II, Van der Put / KL / W1, Branching Percolation, & Two-Window Resultant Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1_id/fac/ml/vdc/cnv/f1a={metrics['a1_top_id_viols']}/"
        f"{metrics['a1_phase_fac_viols']}/{metrics['a1_mellin_top_viols']}/{metrics['a1_vdc_ineq_viols']}/"
        f"{metrics['a1_conv_viols']}/{metrics['a1_f1a_sym_viols']}, "
        f"a2_m/fft/flw/hr/kl/pnk={metrics['a2_mass_viols']}/{metrics['a2_fft_viols']}/"
        f"{metrics['a2_flow_viols']}/{metrics['a2_haar_viols']}/{metrics['a2_kl_viols']}/"
        f"{metrics['a2_pinsker_viols']}, "
        f"a3_ev/mir/res/cap={metrics['a3_everett_shift_viols']}/{metrics['a3_mirror_sum_viols']}/"
        f"{metrics['a3_resultant_id_viols']}/{metrics['a3_defect_cap_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"VdC(B={metrics['a1_last_b']}: vdc/cs={metrics['a1_last_half_vdc_over_cs']}, "
        f"vdc/mn={metrics['a1_last_half_vdc_over_main']}, t2_l4/mn={metrics['a1_last_half_type2_l4_over_main']}, "
        f"r_mod3={metrics['a1_last_half_r_mod3_ratio']}) | foil2_sep={metrics['foil2_separated']}"
    )
    print(
        f"VanDerPut(B={metrics['a2_last_b']}: chi2={metrics['a2_last_chi2']}, kl={metrics['a2_last_kl']}, "
        f"tv={metrics['a2_last_tv']}, w1_2={metrics['a2_last_w1_2adic']}, w1_R={metrics['a2_last_w1_arch']}, "
        f"D*/box={metrics['a2_last_star_disc_over_box']}, max_box={metrics['a2_last_max_box_ratio']}, "
        f"box+/-={metrics['a2_last_box_plus_sc']}/{metrics['a2_last_box_minus_sc']}) | "
        f"Perc(B={metrics['a3_last_b']}: emp/cr4B={metrics['a3_last_3p1_emp_cram_4b']}/"
        f"{metrics['a3_last_3m1_emp_cram_4b']}, mir_j={metrics['a3_last_3p1_joint_indep']}, "
        f"fano_m/l={metrics['a3_last_3p1_fano_msb']}/{metrics['a3_last_3p1_fano_lsb']}) | "
        f"Foil26_ge1={metrics['a4_foil26_ge1_verdict']}(kill={metrics['a4_foil26_ge1_killed']}), "
        f"lt1_np={metrics['a4_l2b_lt1_3p1']}, min_sim={metrics['a4_l2b_min_sim_3p1']}, "
        f"per_only={metrics['a4_periodic_filter_only']}"
    )
    print(
        _format_table(
            ["B", "k", "mode", "|d|/mn", "cs/mn", "H*", "vdc/cs", "vdc/mn", "t2l4/mn", "t2inf/mn", "rmod3"],
            [
                [
                    r["B"],
                    r["k"],
                    r["mode_k"],
                    r["delta_over_main"],
                    r["cs_over_main"],
                    r["best_h"],
                    r["vdc_over_cs"],
                    r["vdc_over_main"],
                    r["type2_l4_over_main"],
                    r["type2_linf_over_main"],
                    r["r_mod3_ratio"],
                ]
                for r in a1["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "k", "chi2", "kl", "tv", "w1_2adic", "w1_arch", "D*/box", "max_box", "box+", "box-"],
            [
                [
                    r["B"],
                    r["k"],
                    r["chi2"],
                    r["kl"],
                    r["tv"],
                    r["w1_2adic"],
                    r["w1_arch"],
                    r["star_disc_over_box"],
                    r["max_box_ratio"],
                    r["box_plus_sc"],
                    r["box_minus_sc"],
                ]
                for r in a2["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "map", "s_B", "s_2B", "s_4B", "e/c_B", "e/c_2B", "e/c_4B", "j_indep", "f_msb", "f_lsb", "min_sim"],
            [
                [
                    r["B"],
                    r["map"],
                    r["surv_b"],
                    r["surv_2b"],
                    r["surv_4b"],
                    r["emp_cram_b"],
                    r["emp_cram_2b"],
                    r["emp_cram_4b"],
                    r["joint_indep"],
                    r["fano_msb_2b"],
                    r["fano_lsb_2b"],
                    r["min_sim_def_2b"],
                ]
                for r in a3["rows"]
                if int(r["B"]) >= max(10, int(a3["last_b"]) - 2)
            ],
        )
    )
    print(
        _format_table(
            ["B", "L", "map", "bal", "nonper", "pass>=1", "pass<1", "min_sim", "gcd>1"],
            [
                [
                    r["B"],
                    r["L"],
                    r["map"],
                    r["ballot_surv"],
                    r["nonper_cnt"],
                    r["np_pass_ge1"],
                    r["np_pass_lt1"],
                    r["min_sim_def"],
                    r["frac_gcd_gt1"],
                ]
                for r in a4["nonper_rows"]
                if int(r["B"]) == int(a4["last_b"])
            ],
        )
    )


def register_lab_sprint_b_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register post-L2 zero-Lean sprint batch B subcommands (`DE-0227`..`DE-0232`)."""
    p_op = lab_sub.add_parser(
        "orbit-postnikov",
        help="Run zero-Lean closed 3-power orbit, Postnikov Holder, ballot 3-adic Mellin, & Bernstein sprint",
    )
    p_op.add_argument("--max-bits", type=int, default=16, help="Max 2-adic bit width B")
    p_op.add_argument("--max-ballot-l", type=int, default=14, help="Max strict-ballot word length L")
    p_op.add_argument("--max-coal-bits", type=int, default=14, help="Max shell bit width B for coalescence census")
    p_op.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_op.add_argument("--json", action="store_true", help="Emit JSON")

    p_v3 = lab_sub.add_parser(
        "v3-syracuse",
        help="Run zero-Lean v3-Lyapunov, Binomial-Markov conductor shell, Syracuse Mellin, & dual abc sprint",
    )
    p_v3.add_argument("--max-bits", type=int, default=16, help="Max 2-adic bit width B")
    p_v3.add_argument("--max-m", type=int, default=8, help="Max Syracuse odd-step depth M (3^M)")
    p_v3.add_argument("--max-abc-bits", type=int, default=14, help="Max shell bit width B for dual abc scan")
    p_v3.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_v3.add_argument("--json", action="store_true", help="Emit JSON")

    p_as = lab_sub.add_parser(
        "affine-spectral",
        help="Run zero-Lean affine-group spectral gap, Postnikov ladder, Shmerkin L^q, & #564 mod-3 sprint",
    )
    p_as.add_argument("--max-bits", type=int, default=14, help="Max B = S + k for affine operator A_{S,k}")
    p_as.add_argument("--max-k", type=int, default=9, help="Max target bit width k for affine operator")
    p_as.add_argument("--max-post-bits", type=int, default=16, help="Max 2-adic bit width B for Postnikov ladder")
    p_as.add_argument("--max-lq-bits", type=int, default=14, help="Max word length L for Shmerkin L^q spectrum")
    p_as.add_argument("--max-foil-bits", type=int, default=12, help="Max shell bit width B for #564 mod-3 scan")
    p_as.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_as.add_argument("--json", action="store_true", help="Emit JSON")

    p_mb = lab_sub.add_parser(
        "modp-backward",
        help="Run zero-Lean signed inter-shell Mellin, F_p affine walk, #579 backward tree, & dual carry sprint",
    )
    p_mb.add_argument("--max-bits", type=int, default=16, help="Max 2-adic bit width B for signed Mellin & linear arc")
    p_mb.add_argument("--max-ballot-l", type=int, default=12, help="Max strict-ballot length L for mod p equidistribution")
    p_mb.add_argument("--max-up-bits", type=int, default=14, help="Max shell bit width B for #579 backward tree")
    p_mb.add_argument("--max-foil-bits", type=int, default=12, help="Max shell bit width B for non-periodic champion check")
    p_mb.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_mb.add_argument("--json", action="store_true", help="Emit JSON")

    p_ss = lab_sub.add_parser(
        "sobolev-sumprod",
        help="Run zero-Lean Archimedean Ruelle-Sobolev, 2-adic sum-product, Krasikov mod-3^a, & non-return sprint",
    )
    p_ss.add_argument("--max-bits", type=int, default=14, help="Max 2-adic bit width B for Ruelle-Sobolev transfer")
    p_ss.add_argument("--max-sp-bits", type=int, default=14, help="Max bit width B for sum-product & physical L^p")
    p_ss.add_argument("--max-kras-bits", type=int, default=14, help="Max shell bit width B for Krasikov mod-3^a & return")
    p_ss.add_argument("--max-foil-bits", type=int, default=12, help="Max shell bit width B for multi-horizon extinction")
    p_ss.add_argument("--seed", type=int, default=20261219, help="Deterministic seed")
    p_ss.add_argument("--json", action="store_true", help="Emit JSON")

    p_vv = lab_sub.add_parser(
        "vdc-vanderput",
        help="Run zero-Lean van der Corput/Type-II, van der Put/KL/W1, percolation, & 2-window resultant sprint",
    )
    p_vv.add_argument("--max-bits", type=int, default=14, help="Max 2-adic bit width B for VdC/Type-II top shell")
    p_vv.add_argument("--max-tp-bits", type=int, default=14, help="Max bit width B for van der Put / KL / W1")
    p_vv.add_argument("--max-perc-bits", type=int, default=14, help="Max shell bit width B for percolation/Fano")
    p_vv.add_argument("--max-foil-bits", type=int, default=12, help="Max shell bit width B for non-periodic check")
    p_vv.add_argument("--seed", type=int, default=0, help="Deterministic seed")
    p_vv.add_argument("--json", action="store_true", help="Emit JSON")

    p_pm = lab_sub.add_parser(
        "peeling-mellin",
        help="Run zero-Lean 1-branch peeling, top-Mellin Holder/Burgess, & shadow record-floor sprint",
    )
    p_pm.add_argument("--max-bits", type=int, default=14, help="Max 2-adic bit width B for peeling & top Mellin")
    p_pm.add_argument("--max-d", type=int, default=6, help="Max 1-branch peeling depth D")
    p_pm.add_argument("--max-ballot-bits", type=int, default=12, help="Max strict-ballot bit width for top Mellin")
    p_pm.add_argument("--max-shadow-bits", type=int, default=12, help="Max shell bit width B for record floor")
    p_pm.add_argument("--max-foil-bits", type=int, default=12, help="Max shell bit width B for Foil 26/non-per check")
    p_pm.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_pm.add_argument("--json", action="store_true", help="Emit JSON")


def _print_lab_peeling_mellin(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab 1-Branch Peeling, Top-Mellin Holder, & Shadow Record-Floor Sprint "
        f"(exact_viols={metrics['exact_viols']}: a1={metrics['a1_peel_id_viols']}/"
        f"{metrics['a1_f1a_sym_viols']}/{metrics['a1_mod_aj_cap_viols']}/{metrics['a1_f5_id_viol']}, "
        f"a2={metrics['a2_parseval_viols']}/{metrics['a2_inner_viols']}/"
        f"{metrics['a2_gauss_mod_viols']}/{metrics['a2_gauss_trans_viols']}/{metrics['a2_f1a_mellin_viols']}, "
        f"a3={metrics['a3_carry_cap_viols']}/{metrics['a3_shadow_win_viols']}/"
        f"{metrics['a3_leading_zero_viols']}/{metrics['a3_refl_boundary_viols']}, "
        f"a4_div={metrics['a4_foil_div_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | foil2_sep={metrics['foil2_separated']}"
    )
    print(
        f"Peeling(B={a1['last_b']}, D={a1['last_d']}): sgn={a1['last_b2_signed_over_main']:.5f}, "
        f"cs={a1['last_b2_top_cs_over_main']:.5f}, peel={a1['last_b2_peel_over_main']:.5f}, "
        f"u0_t1={a1['last_b2_u0_share_t1']:.4f}, mod3_cxl={a1['last_b2_mod3_cancel']:.4f}, "
        f"d_ladder={a1['d_ladder_bsub2']}"
    )
    print(
        f"Mellin(B={a2['last_b']}): H1/H43/H2/H4/Hinf={a2['last_b2_h1']:.4f}/"
        f"{a2['last_b2_h43']:.4f}/{a2['last_b2_h2']:.4f}/{a2['last_b2_h4']:.4f}/{a2['last_b2_hinf']:.4f} | "
        f"burgess={a2['last_b2_burgess']:.4f} | loc={a2['last_b2_mellin_loc']:.4f} | "
        f"ipr={a2['last_b2_mellin_ipr']:.3f} | Bal(B={a2['bal_b']}): h2/hinf/loc/ipr="
        f"{a2['bal_h2']:.4f}/{a2['bal_hinf']:.4f}/{a2['bal_mellin_loc']:.4f}/{a2['bal_mellin_ipr']:.3f}"
    )
    print(
        _format_table(
            ["map", "surv", "min_z3", "0+", "1-", "j/5", "mean_tau0", "tau0_exp", "mu12", "mu60"],
            [
                [
                    name,
                    row["last_surv"],
                    row["last_min_z_a"],
                    f"{row['mass_0plus']:.5f}",
                    f"{row['mass_1minus']:.5f}",
                    f"{row['mass_j5']:.5f}",
                    f"{row['mean_tau0']:.3f}",
                    f"{row['tau0_decay_exp']:.5f}",
                    row["mu_record_12"],
                    row["mu_record_60"],
                ]
                for name, row in a3["system_rows"].items()
            ],
        )
    )
    print(
        f"Foil26: bare={a4['bare_verdict']}(killed={a4['bare_killed_count']}), "
        f"unit_pos={a4['unit_pos_verdict']}(killed={a4['unit_pos_killed_count']}), "
        f"per_only(bare/up)={a4['bare_per_only']}/{a4['unit_pos_per_only']}"
    )
    print(
        _format_table(
            ["map", "np(2B..8B)", "bare_pass", "up_pass", "v2max"],
            [
                [r["system"], r["np_counts"], r["bare_np_pass"], r["unit_pos_np_pass"], r["max_syr_v2"]]
                for r in a4["nonperiodic_rows"]
            ],
        )
    )


def dispatch_lab_sprint_b_command(args: argparse.Namespace) -> bool:
    """Execute sprint batch B command if matched, returning True if handled."""
    subcmd = args.lab_command
    if subcmd == "orbit-postnikov":
        cfg = OrbitPostnikovBernsteinConfig(max_bits=args.max_bits, max_ballot_l=args.max_ballot_l, max_coal_bits=args.max_coal_bits, seed=args.seed)
        emit_output(OrbitPostnikovBernsteinProbe().run(cfg).to_dict(), args.json, _print_lab_orbit_postnikov)
    elif subcmd == "v3-syracuse":
        cfg = V3LyapunovSyracuseConfig(max_bits=args.max_bits, max_m=args.max_m, max_abc_bits=args.max_abc_bits, seed=args.seed)
        emit_output(V3LyapunovSyracuseProbe().run(cfg).to_dict(), args.json, _print_lab_v3_syracuse)
    elif subcmd == "affine-spectral":
        cfg = AffineSpectralShmerkinConfig(max_bits=args.max_bits, max_k=args.max_k, max_post_bits=args.max_post_bits, max_lq_bits=args.max_lq_bits, max_foil_bits=args.max_foil_bits, seed=args.seed)
        emit_output(AffineSpectralShmerkinProbe().run(cfg).to_dict(), args.json, _print_lab_affine_spectral)
    elif subcmd == "modp-backward":
        cfg = SignedMellinModPBackwardConfig(max_bits=args.max_bits, max_ballot_l=args.max_ballot_l, max_up_bits=args.max_up_bits, max_foil_bits=args.max_foil_bits, seed=args.seed)
        emit_output(SignedMellinModPBackwardProbe().run(cfg).to_dict(), args.json, _print_lab_modp_backward)
    elif subcmd == "sobolev-sumprod":
        cfg = SobolevSumProductReturnConfig(max_bits=args.max_bits, max_sp_bits=args.max_sp_bits, max_kras_bits=args.max_kras_bits, max_foil_bits=args.max_foil_bits, seed=args.seed)
        emit_output(SobolevSumProductReturnProbe().run(cfg).to_dict(), args.json, _print_lab_sobolev_sumprod)
    elif subcmd == "vdc-vanderput":
        cfg = VdcVanderputPercolationConfig(max_bits=args.max_bits, max_tp_bits=args.max_tp_bits, max_perc_bits=args.max_perc_bits, max_foil_bits=args.max_foil_bits, seed=args.seed)
        emit_output(VdcVanderputPercolationProbe().run(cfg).to_dict(), args.json, _print_lab_vdc_vanderput)
    elif subcmd == "peeling-mellin":
        cfg = PeelingMellinShadowConfig(
            max_bits=args.max_bits,
            max_d=args.max_d,
            max_ballot_bits=args.max_ballot_bits,
            max_shadow_bits=args.max_shadow_bits,
            max_foil_bits=args.max_foil_bits,
            seed=args.seed,
        )
        emit_output(PeelingMellinShadowProbe().run(cfg).to_dict(), args.json, _print_lab_peeling_mellin)
    else:
        return False
    return True


# APAF Bioinformatics | cli_lab_sprints_b.py | Approved | 2026-12-19
