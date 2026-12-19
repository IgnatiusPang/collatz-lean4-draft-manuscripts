"""Wall 1 Lab post-L2 zero-Lean sprint CLI subcommands (DE-0219 to DE-0226)."""

from __future__ import annotations

import argparse
from typing import Dict

from .cli_framework import emit_output, format_table as _format_table
from .wall1_lab import (
    BilinWalshShadowConfig,
    BilinWalshShadowProbe,
    BilinearDecouplingSprintConfig,
    BilinearDecouplingSprintProbe,
    ConvergentLyapunovSprintConfig,
    ConvergentLyapunovSprintProbe,
    DualThreeAdicTransferConfig,
    DualThreeAdicTransferProbe,
    FullHaloGaussAutomatonConfig,
    FullHaloGaussAutomatonProbe,
    MsbVdcShadowConfig,
    MsbVdcShadowProbe,
    PostL2SignedSprintConfig,
    PostL2SignedSprintProbe,
    RidoutHaloExcisionConfig,
    RidoutHaloExcisionProbe,
)


def _print_lab_post_l2_sprint(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Post-L2 Signed & Bilinear Sprint "
        f"(exact/oddz/twin/bilin_v={metrics['exact_viols']}/{metrics['all_odd_z_viols']}/"
        f"{metrics['twin_reflection_viols']}/{metrics['bilinear_eq_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"sqrt_exp={metrics['sqrt_ceiling_exp']:.5f} (L/B={metrics['l_crit_over_b']:.2f}) | "
        f"blowup75={metrics['max_blowup_75']:.2f}x | L1*Linf/CS>={metrics['min_l1_cs_ratio']:.2f}x | "
        f"S4_rem>={metrics['min_s4_rem_ratio']:.4f}"
    )
    print(
        f"LinearMellin err(ev/od)={metrics['max_contract_err_even']:.2e}/{metrics['max_contract_err_odd']:.2e} | "
        f"adjoint_subthreshold_insuff={metrics['adjoint_subthreshold_insufficient']} | "
        f"both_killed_by_foils={metrics['both_killed_by_foils']} | "
        f"sign_sep(3x+1/3x-1)={metrics['sign_sep_3x1_vs_3xm1']}"
    )
    ext_rows = [
        [
            r["B"],
            r["odd_count"],
            r["extinct_L_3x_p1"],
            f"{r['extinct_L_over_B']:.2f}",
            r["extinct_L_3x_m1"],
            r["alive_3x_mk_6B"],
            r["alive_5x_p1_4B"],
            f"{r['peak_log2_excursion']:.2f}",
            f"{r['cramer_ballot_pred_at_L']:.3f}",
        ]
        for r in metrics["extinction"]["shell_rows"]
    ]
    print(
        _format_table(
            ["B", "odd_N", "L*(3x+1)", "L*/B", "L*(3x-1)", "f1b@6B", "5p1@4B", "peak_log2", "cramer_pred"],
            ext_rows,
        )
    )

def _print_lab_bilinear_decoupling(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Bilinear Decoupling & Strict-Ballot Conductor Sprint "
        f"(zw/mod4/top2/ghost={metrics['zero_carry_viols']}/{metrics['mod4_viols']}/"
        f"{metrics['top2_annihil_viols']}/{metrics['ghost_sign_viols']}, "
        f"fft_err={metrics['max_fourier_id_err']:.2e}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"bilin_L1/main={metrics['min_bilin_abs_over_main']}..{metrics['max_bilin_abs_over_main']} | "
        f"max_rho_overlap={metrics['max_rho_overlap']} | "
        f"C_B(B-4)_ratio={metrics['max_third_ratio_B_sub4']} (cs={metrics['last_third_cs_val']:.3e})"
    )
    print(
        f"Filter1_collapse={metrics['filter1_delta_plus_collapse']} (delta_last={metrics['delta_plus_last']:.2e}) | "
        f"FoilGate(anchor/upward)={metrics['anchor_foil_verdict']}/{metrics['upward_foil_verdict']} "
        f"(up_killed={metrics['upward_killed_count']}) | "
        f"max L*/B={metrics['max_L_star_over_B']}, L_up*/B={metrics['max_L_up_over_B']}"
    )
    b_rows = [
        [
            r["N"],
            f"{r['N1']}+{r['N2']}",
            r["B"],
            r["k"],
            r["exact_prob"],
            r["main"],
            r["bilin_abs_over_main"],
            r["cs_over_main"],
            r["rho_overlap"],
            f"{r['top_y_s']}/{r['top_z_s']}",
        ]
        for r in metrics["audit1_bilinear"]["splits"]
    ]
    print(
        _format_table(
            ["N", "N1+N2", "B", "k", "exactP", "main", "bilin/m", "CS/m", "rho_ov", "spk(y/z)"],
            b_rows,
        )
    )
    print()
    c_rows = [
        [
            r["B"],
            r["ballot_count"],
            r["top_s4_diff"],
            r["second_s4_diff"],
            r["third_s4_diff_B_sub4"],
            r["third_ratio_s4_odd"],
            r["third_cs_val"],
            r["upper_half_share"],
            r["argmax_r"],
        ]
        for r in metrics["audit2_conductor"]["rows"]
    ]
    print(
        _format_table(
            ["B", "|C_B|", "S4(B-2)", "S4(B-3)", "S4(B-4)", "r(B-4)", "CS(B-4)", "up_half", "max_r"],
            c_rows,
        )
    )
    print()
    e_rows = [
        [
            r["B"],
            r["L_star_3x_p1"],
            r["L_star_over_B"],
            r["L_up_3x_p1"],
            r["L_up_over_B"],
            r["L_star_3x_m1"],
            r["L_star_3x_p5"],
            r["L_star_5x_p1"],
            r["delta_plus_3x_p1"],
            r["dioph_gap_3x_p1"],
        ]
        for r in metrics["audit3_extinction"]["rows"]
    ]
    print(
        _format_table(
            ["B", "L*(3+)", "L*/B", "Lup(3+)", "Lup/B", "L*(3-)", "L*(3+5)", "L*(5+1)", "delta+", "gap"],
            e_rows,
        )
    )

def _print_lab_convergent_sprint(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Multi-Horizon Convergent-Chord & Lyapunov Sprint (DE-0223) "
        f"(u/mono/chord/det/wind={metrics['u_viols']}/{metrics['mono_viols']}/"
        f"{metrics['chord_viols']}/{metrics['det_viols']}/{metrics['winding_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"foils={metrics['foil_count']} (target_captured={metrics['all_target_a3_captured_by_repeat']}, "
        f"periodic={metrics['periodic_foil_verdict']}, chord_ban={metrics['chord_foil_verdict']} "
        f"[{metrics['chord_killed_count']}], lyap_ban={metrics['lyap_foil_verdict']} "
        f"[{metrics['lyap_killed_count']}])"
    )
    print(
        f"B>=10 nonperiodic={metrics['all_b_ge_10_nonperiodic']} | "
        f"max def/gap(B>=10)={metrics['max_b_ge_10_defect_over_gap']:.5f} | "
        f"max def/gap(top_B)={metrics['max_top_b_defect_over_gap']:.5f} | "
        f"max Z_hover={metrics['max_b_ge_10_z_hover']:.5f}"
    )
    rows = [
        [
            r["B"],
            r["map"],
            r["champ_x0"],
            f"{r['bd']}/{r['horizon_21B']}",
            "rep" if r["has_repeat"] else "non-rep",
            f"{r['peak_surplus_bits']:.2f}",
            f"{r['z_total']:.4f}",
            f"{r['cz_over_x0c']:.5f}",
            f"{r['max_conv_defect_over_gap']:.5f}",
        ]
        for r in metrics["audit3_champions"]["rows"]
    ]
    print(
        _format_table(
            ["B", "map", "champ_x0", "bd/21B", "chord", "max_s", "Z_tot", "cZ/(x0+c)", "max_def/gap"],
            rows,
        )
    )

def _print_lab_ridout_halo(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Ridout Rational Halo Excision & Off-Halo L4 Sprint "
        f"(twin/fft/id/recon={metrics['twin_inv_viols']}/{0 if a2['max_fft_err'] <= 1e-10 else 1}/"
        f"{a3['id_viols']}/{metrics['recon_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"wrap_delta(B>=12)={metrics['large_b_wrap_delta']} | "
        f"S4_slope(tight/wide)={metrics['tight_last_s4_slope']}/{metrics['wide_last_s4_slope']} "
        f"(flat={a2['flat_s4_slope']}) | Linf_slope(wide)={metrics['wide_last_linf_slope']} (crit={a2['linf_crit_slope']})"
    )
    print(
        f"same_mask_L4(max>=12/last/rising)={metrics['same_mask_max_ge12']}/{metrics['last_same_mask_ratio']}/{metrics['same_mask_l4_rising']} | "
        f"evolved_L4={metrics['last_evolved_ratio']} | max_shift_leak={metrics['max_shift_leak']} | "
        f"phys_CS_bulk(delta/qtr)={metrics['delta_last_phys_cs_bulk']}/{metrics['quart_last_phys_cs_bulk']} | "
        f"cs/main={metrics['delta_cs_over_main']}x | m+1_poly={metrics['poly_m1_barrier_hit']} (B^1.64={metrics['spot_last_poly_scaled']}) | "
        f"foil2_sep={metrics['foil2_separated']}"
    )
    wide_rows = [
        [
            r["B"],
            r["halo_density"],
            f"{r['s4_all']:.3e}",
            f"{r['s4_bulk']:.3e}",
            r["s4_bulk_share"],
            f"{r['linf_bulk']:.4f}",
            f"{r['s4_diff_bulk']:.3e}",
            r["ham_s4_share"],
        ]
        for r in a2["regimes"][1]["rows"]
    ]
    print(
        _format_table(
            ["B", "h_dens", "S4_all", "S4_bulk", "share", "Linf_b", "S4diff_b", "ham_sh"],
            wide_rows,
        )
    )
    spot_rows = [
        [
            r["B"],
            r["m_hi_plus1"],
            f"{r['v_m_plus1']:.3e}",
            r["poly_scaled"],
            f"{r['v_a_now']:.3e}",
            f"{r['v_clone_nb']:.3e}",
            f"{r['v_3powB']:.3e}",
        ]
        for r in a2["high_b_spot_rows"]
    ]
    print(
        _format_table(
            ["spot_B", "mh+1", "mu(3^(mh+1))", "B^1.64*mu", "mu(a*3^ma)", "mu(clone_nb)", "mu(3^B)"],
            spot_rows,
        )
    )
    step_rows = [
        [
            r["B"],
            r["global_l4_ratio"],
            r["same_mask_bulk_l4_ratio"],
            r["evolved_bulk_l4_ratio"],
            r["parent_in_halo_leak_share"],
            r["shift_in_halo_leak_share"],
        ]
        for r in a3["rows"]
    ]
    print(
        _format_table(
            ["B->B+1", "glob_L4", "same_L4", "evol_L4", "par_leak", "shf_leak"],
            step_rows,
        )
    )
    d_rows = [
        [
            r["B"],
            r["k"],
            f"{r['true_win_all']:.5f}",
            f"{r['true_win_bulk']:.5f}",
            f"{r['main_all']:.5f}",
            f"{r['phys_cs_bulk']:.5f}",
            f"{r['phys_cs_over_main']}x",
            f"{r['phys_l8_bulk']:.5f}",
            r["top_halo_cancel_ratio"],
        ]
        for r in a4["delta_mode"]["rows"]
    ]
    print(
        _format_table(
            ["B", "k", "win_all", "win_bulk", "main", "physCS_b", "cs/main", "physL8_b", "halo_cxl"],
            d_rows,
        )
    )

def _print_lab_dual_3adic(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Dual 3-Adic Transfer & Hybrid Factorisation Sprint "
        f"(sib/ham3/hyb/mel3/cob/f1a={metrics['sibling_parseval_viols']}/{metrics['ham3_rec_viols']}/"
        f"{metrics['hyb_err_viols']}/{metrics['mellin3_viols']}/{metrics['coboundary_id_viols']}/"
        f"{metrics['foil1a_sym_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"q_c(s2_ratio/linf/slope/pow2)={metrics['crit_s2_last_ratio']}/{metrics['crit_last_linf']}/"
        f"{metrics['crit_linf_slope']}/{metrics['crit_in_pow2_locus']} | "
        f"q=0.5(linf)={metrics['half_last_linf']}"
    )
    print(
        f"hyb(rho23/cs_tgt/triv_tgt/coset_tgt)={metrics['last_quart_rho23']}/{metrics['last_quart_cs_over_target']}x/"
        f"{metrics['last_quart_triv_over_target']}x/{metrics['last_quart_coset_over_target']}x | "
        f"alpha3(half/crit)={metrics['half_alpha_crit_3']}/{metrics['crit_alpha_crit_3']} "
        f"(col={metrics['crit_col_factor']}, top_cs/main={metrics['crit_last_cs_over_main']}x) | "
        f"W2(d0..d4)={metrics['w2_d0_max']}/{metrics['w2_d1_max']}/{metrics['w2_d2_max']}/"
        f"{metrics['w2_d3_max']}/{metrics['w2_d4_max']} | spike_w2={metrics['spike_w2']} | "
        f"foil2_sep={metrics['foil2_separated']}"
    )
    syr_rows = [
        [
            rh["m"],
            f"{rh['s2_unit']:.4f}",
            f"{rh['linf_unit']:.4f}",
            rh["argmax_xi"],
            f"{rc['s2_unit']:.4f}",
            f"{rc['linf_unit']:.4f}",
            rc["argmax_xi"],
            rc["in_pow2_locus"],
        ]
        for rh, rc in zip(a1["prof_half"]["rows"], a1["prof_crit"]["rows"])
    ]
    print(
        _format_table(
            ["m", "half_S2", "half_Linf", "h_arg", "crit_S2", "crit_Linf", "c_arg", "2^s?"],
            syr_rows,
        )
    )
    hyb_rows = [
        [
            r["B"],
            r["T"],
            r["M"],
            r["k"],
            f"{r['max_hyb_err']:.2e}",
            f"{r['max_err_bound']:.2e}",
            r["rho_23"],
            f"{r['hyb_triv_over_target']}x",
            f"{r['hyb_coset_over_target']}x",
        ]
        for r in a2["quart_rows"]
    ]
    print(
        _format_table(
            ["B", "T", "M", "k", "max_err", "err_bnd", "rho23", "triv/tgt", "coset/tgt"],
            hyb_rows,
        )
    )
    m3_rows = [
        [
            rh["m"],
            rh["top_shell_share"],
            f"{rh['cs_over_main_3']}x",
            rc["top_shell_share"],
            f"{rc['cs_over_main_3']}x",
            f"{rc['top_s4']:.3e}",
        ]
        for rh, rc in zip(a3["q_half"]["rows"], a3["q_crit"]["rows"])
    ]
    print(
        _format_table(
            ["m", "half_topSh", "h_cs/main", "crit_topSh", "c_cs/main", "crit_topS4"],
            m3_rows,
        )
    )

def _print_lab_halo_gauss(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Full-Halo, Gauss-Sum Cross-Spectrum, D-Step Window, & 3-Adic Automaton "
        f"(exact_viols={metrics['exact_viols']}: twin/wrap/dl4={metrics['a1_twin_viols']}/"
        f"{metrics['a1_wrap_viols']}/{metrics['a1_dl4_viols']}, "
        f"xtwin/gmod/grec/cid={metrics['a2_cross_twin_viols']}/{metrics['a2_gauss_mod_viols']}/"
        f"{metrics['a2_gauss_recon_viols']}/{metrics['a2_coset_id_viols']}, "
        f"rec3={metrics['a3_recon_viols']}, auto/comp/sh={metrics['a4_auto_recon_viols']}/"
        f"{metrics['a4_comp_viols']}/{metrics['a4_shell_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"s4_full={metrics['last_s4_diff_full']} (defl={metrics['last_deflation_ratio']}), "
        f"physCS/main={metrics['last_phys_cs_over_main']}x | "
        f"spot128(3^(B+1)/bigA)={metrics['last_v_3bp1_128']}/{metrics['last_v_big_a_128']}"
    )
    print(
        f"cross(d1/d0)={metrics['last_d1_over_d0']} | top_cxl={metrics['last_top_cxl_ratio']} | "
        f"d4_cxl(q/h)={metrics['last_d4_cxl_q']}/{metrics['last_d4_cxl_h']} | "
        f"tele_q={metrics['last_d4_max_tele_q']} | v2_rat={metrics['last_d4_v2_ratio']} | "
        f"haz_gap={metrics['last_haz_gap']} | foil24={metrics['foil_gate_24_verdict']}"
        f"(killed={metrics['foil_gate_24_killed_count']}) | foil2_sep={metrics['foil2_separated']}"
    )
    h_rows = [
        [
            r["B"],
            r["wrap_delta"],
            r["halo_dens_full"],
            f"{r['s4_diff_trunc']:.3e}",
            f"{r['s4_diff_full']:.3e}",
            r["deflation_ratio"],
            f"{r['linf_bulk_full']:.3e}",
            r["top_bulk_r"],
            f"{r['phys_cs_over_main']}x",
        ]
        for r in a1["b_rows"]
    ]
    print(
        _format_table(
            ["B", "wrap", "h_dens", "s4d_trunc", "s4d_full", "defl", "linf_b", "top_r", "pCS/main"],
            h_rows,
        )
    )
    s_rows = [
        [r["B"], f"{r['v_mhp1']:.3e}", f"{r['v_3bp1']:.3e}", f"{r['v_big_a']:.3e}", f"{r['v_3term']:.3e}"]
        for r in a1["spot_rows"]
    ]
    print(_format_table(["spot_B", "3^(mh+1)", "3^(B+1)", "bigA*3^ma", "3-term3"], s_rows))
    print(
        _format_table(
            ["D_L4", "mult_L4", "excess", "obs_B8"],
            [[r["D"], r["mult_l4"], f"{r['excess']:.3e}", r["obs_b8_ratio"]] for r in a1["d_l4_rows"]],
        )
    )
    print(
        _format_table(
            ["B", "l2_d0", "l2_d1", "d1/d0", "linf_d0", "linf_d1"],
            [
                [
                    r["B"],
                    f"{r['l2_d0']:.3e}",
                    f"{r['l2_d1']:.3e}",
                    r["d1_over_d0"],
                    r["linf_d0"],
                    r["linf_d1"],
                ]
                for r in a2["cross_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "k", "d", "gap_tot", "gap_eq", "eq_sh", "top_cxl"],
            [
                [
                    r["B"],
                    r["k"],
                    r["d"],
                    f"{r['gap_total']:.3e}",
                    f"{r['gap_eq']:.3e}",
                    r["eq_share"],
                    r["top_cxl_ratio"],
                ]
                for r in a2["gap_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "D", "cxl_q", "cxl_h", "tele_q", "tele_h", "v2_rat"],
            [
                [
                    r["B"],
                    r["D"],
                    r["cxl_q"],
                    r["cxl_h"],
                    r["max_tele_q"],
                    r["max_tele_h"],
                    r["v2_step_ratio"],
                ]
                for r in a3["rows"]
            ],
        )
    )
    print(
        _format_table(
            ["B", "s2b+", "s2b-", "s2b_3x5", "s2b_F3", "haz+", "haz-", "haz_gap", "zt+", "zt5"],
            [
                [
                    r["B"],
                    r["s2b_plus"],
                    r["s2b_minus"],
                    r["s2b_3x5"],
                    r["s2b_f3"],
                    r["haz_plus"],
                    r["haz_minus"],
                    f"{r['haz_gap']:.2e}",
                    r["zt_frac_plus"],
                    r["zt_frac_3x5"],
                ]
                for r in a4["haz_rows"]
            ],
        )
    )


def register_lab_sprint_a_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register post-L2 zero-Lean sprint batch A subcommands (`DE-0219`..`DE-0226`)."""
    p_pl2 = lab_sub.add_parser(
        "post-l2-sprint",
        help="Run zero-Lean post-L2 signed Mellin, adjoint T*, bilinear horizon, & extinction sprint (DE-0219+)",
    )
    p_pl2.add_argument("--max-bits", type=int, default=16, help="Maximum bit width B for Mellin/FFT checks")
    p_pl2.add_argument("--max-ballot-bits", type=int, default=14, help="Maximum bit width B for strict-ballot enum")
    p_pl2.add_argument("--max-extinct-bits", type=int, default=14, help="Maximum bit width B for extinction census")
    p_pl2.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_pl2.add_argument("--json", action="store_true", help="Emit JSON")

    p_bd = lab_sub.add_parser(
        "bilinear-decoupling",
        help="Run 2-block bilinear spike disjointness, C_B multi-shell conductor, & extinction sprint (DE-0221+)",
    )
    p_bd.add_argument("--max-bilin-n", type=int, default=16, help="Max total word bits N for 2-block bilinear FFT")
    p_bd.add_argument("--max-ballot-bits", type=int, default=14, help="Max bits B for strict-ballot conductor FFT")
    p_bd.add_argument("--max-census-bits", type=int, default=16, help="Max bits B for odd-seed extinction census")
    p_bd.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_bd.add_argument("--json", action="store_true", help="Emit JSON")

    p_cs = lab_sub.add_parser(
        "convergent-sprint",
        help="Run zero-Lean multi-horizon {2, 3} convergent-chord & monotone Lyapunov sprint (DE-0223)",
    )
    p_cs.add_argument("--max-bits", type=int, default=14, help="Max bit width B for strict-ballot champions")
    p_cs.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_cs.add_argument("--json", action="store_true", help="Emit JSON")

    p_rh = lab_sub.add_parser(
        "ridout-halo",
        help="Run zero-Lean Ridout-avoided rational unwrapping halo excision & off-halo L4 sprint",
    )
    p_rh.add_argument("--max-bits", type=int, default=16, help="Max bit width B for exact transfer FFTs")
    p_rh.add_argument("--alpha", type=float, default=0.25, help="Modular depth exponent alpha (mod 2^((1-alpha)B))")
    p_rh.add_argument("--beta", type=float, default=0.12, help="Denominator bound exponent beta (b <= 2^(beta B))")
    p_rh.add_argument("--gamma", type=float, default=0.18, help="Numerator bound exponent gamma (a <= 2^(gamma B))")
    p_rh.add_argument("--delta", type=float, default=0.10, help="Target window exponent delta (k = round(delta B))")
    p_rh.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_rh.add_argument("--json", action="store_true", help="Emit JSON")

    p_d3 = lab_sub.add_parser(
        "dual-3adic",
        help="Run zero-Lean dual 3-adic transfer, hybrid 2-adic/3-adic factorisation, & Mellin-3 sprint",
    )
    p_d3.add_argument("--max-m", type=int, default=8, help="Max 3-adic depth m (3^m)")
    p_d3.add_argument("--max-bits", type=int, default=16, help="Max 2-adic bit width B")
    p_d3.add_argument("--max-ham-t", type=int, default=10, help="Max Hamming prefix length T")
    p_d3.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_d3.add_argument("--json", action="store_true", help="Emit JSON")

    p_hg = lab_sub.add_parser(
        "halo-gauss",
        help="Run zero-Lean full m_hi=B halo, Gauss-sum cross-spectrum, D-step window, & 3-adic automaton sprint",
    )
    p_hg.add_argument("--max-bits", type=int, default=16, help="Max 2-adic bit width B")
    p_hg.add_argument("--max-auto-bits", type=int, default=14, help="Max shell bit width B for automaton scan")
    p_hg.add_argument("--max-delta", type=int, default=4, help="Max shift delta for X_{M,delta}")
    p_hg.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_hg.add_argument("--json", action="store_true", help="Emit JSON")

    p_ms = lab_sub.add_parser(
        "msb-shadow",
        help="Run Mod-6/A2 VdC, High-Bit MSB KL/JS tripling, & 3-adic shadow no-wrap sprint",
    )
    p_ms.add_argument("--max-bits", type=int, default=14, help="Max bit width B for Mod-6/A2 VdC")
    p_ms.add_argument("--max-msb-bits", type=int, default=14, help="Max bit width B for MSB KL/JS tripling")
    p_ms.add_argument("--max-shadow-bits", type=int, default=12, help="Max bit width B / word length L for shadow lock")
    p_ms.add_argument("--max-foil-bits", type=int, default=12, help="Max bit width B for non-periodic scan")
    p_ms.add_argument("--seed", type=int, default=42, help="Deterministic seed")
    p_ms.add_argument("--json", action="store_true", help="Emit JSON")

    p_bw = lab_sub.add_parser(
        "bilin-walsh",
        help="Run D-step bilinear unrolling, pure-MSB Walsh-Hadamard, & X_t shadow-preimage sprint",
    )
    p_bw.add_argument("--max-bits", type=int, default=14, help="Max bit width B for D-step bilinear unrolling")
    p_bw.add_argument("--max-d", type=int, default=4, help="Max unrolling depth D")
    p_bw.add_argument("--max-walsh-bits", type=int, default=14, help="Max bit width B for pure-MSB FWHT")
    p_bw.add_argument("--max-shadow-bits", type=int, default=12, help="Max bit width B / tree L for X_t shadow")
    p_bw.add_argument("--max-foil-bits", type=int, default=12, help="Max bit width B for non-periodic Syracuse scan")
    p_bw.add_argument("--seed", type=int, default=20261219, help="Deterministic seed")
    p_bw.add_argument("--json", action="store_true", help="Emit JSON")


def _print_lab_msb_shadow(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab Mod-6/A2 VdC, MSB KL/JS Tripling, & 3-Adic Shadow No-Wrap Sprint "
        f"(exact_viols={metrics['exact_viols']}, foil2_sep={metrics['foil2_separated']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"mod6/a2_q3={metrics['a1_last_q3_vdc_mod6_over_main']}/{metrics['a1_last_q3_vdc_a2_mod6_over_main']} | "
        f"r_mod3(full/bare)={metrics['a1_last_half_full_r_mod3']}/{metrics['a1_last_half_bare_r_mod3']}"
    )
    print(
        f"MSB_90(kl/net/js_c/int_kl)={metrics['a2_a90_last_kl']}/{metrics['a2_a90_last_net_kl']}/"
        f"{metrics['a2_a90_last_js_over_cost']}/{metrics['a2_a90_last_int_kl']} | "
        f"Shadow_d4(p1/m1)={metrics['a3_last_p1_lock_d4']}/{metrics['a3_last_m1_lock_d4']} | "
        f"Foil26(bare/ret)={metrics['a4_bare_verdict']}({metrics['a4_bare_killed_count']})/"
        f"{metrics['a4_ret_verdict']}({metrics['a4_ret_killed_count']}) | "
        f"per_only={metrics['a4_periodic_filter_only']}"
    )
    print(
        _format_table(
            ["B", "k", "mk", "r_m3", "b_m3", "vdc_a1", "vdc_m6", "a2_m6", "a2_sgn"],
            [
                [
                    r["B"],
                    r["k"],
                    r["mode_k"],
                    r["full_r_mod3"],
                    r["bare_r_mod3"],
                    r["vdc_a1_over_main"],
                    r["vdc_mod6_over_main"],
                    r["vdc_a2_mod6_over_main"],
                    r["vdc_a2_sgn_mod6_over_main"],
                ]
                for r in metrics["audit1"]["rows"]
            ],
        )
    )
    print()
    print(
        _format_table(
            ["B", "al", "kl_cur", "js_p", "cost", "net_kl", "chi2", "int_kl", "b0+", "b0-", "bl-"],
            [
                [
                    r["B"],
                    r["alpha"],
                    r["kl_cur"],
                    r["js_p"],
                    r["tripling_cost"],
                    r["net_kl_delta"],
                    r["chi2_cur"],
                    r["int_kl"],
                    r["box0_plus"],
                    r["box0_minus"],
                    r["boxlast_minus"],
                ]
                for r in metrics["audit2"]["rows"]
            ],
        )
    )
    print()
    print(
        _format_table(
            ["B", "s+", "s-", "s5", "d1+", "d2+", "d4+", "d4-", "kl3+", "kl3-", "kl3_5"],
            [
                [
                    r["B"],
                    r["surv_p1"],
                    r["surv_m1"],
                    r["surv_5p1"],
                    r["p1_lock_d1"],
                    r["p1_lock_d2"],
                    r["p1_lock_d4"],
                    r["m1_lock_d4"],
                    r["p1_msb3_kl"],
                    r["m1_msb3_kl"],
                    r["f5_msb3_kl"],
                ]
                for r in metrics["audit3"]["rows"]
            ],
        )
    )
    print()
    print(
        _format_table(
            ["sys", "np_2B", "np_4B", "np_6B", "np_8B", "bare_2B", "ret_2B", "ret_4B"],
            [
                [
                    r["system"],
                    r["np_counts"][0],
                    r["np_counts"][1],
                    r["np_counts"][2],
                    r["np_counts"][3],
                    r["bare_np_pass"][0],
                    r["ret_np_pass"][0],
                    r["ret_np_pass"][1],
                ]
                for r in metrics["audit4"]["nonperiodic_rows"]
            ],
        )
    )


def _print_lab_bilin_walsh(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    print(
        f"=== Wall 1 Lab D-Step Bilinear, Pure-MSB Walsh-Hadamard, & X_t Shadow-Preimage Sprint "
        f"(exact_viols={metrics['exact_viols']}, foil2_sep={metrics['foil2_separated']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | "
        f"Bilin(wop/tri/op)={metrics['a1_last_b2_wop_over_main']}/{metrics['a1_last_b2_tri_over_main']}/"
        f"{metrics['a1_last_b2_op_over_main']} (q3={metrics['a1_last_q3_wop_over_main']}, "
        f"d/t={metrics['a1_last_b2_diag_over_total']}, phi={metrics['a1_last_b2_distinct_phi']})"
    )
    print(
        f"Walsh_90(bal_L1/chi2/cxl)={metrics['a2_last_a90_bal_wh_l1']}/{metrics['a2_last_a90_bal_chi2']}/"
        f"{metrics['a2_last_a90_bal_cxl']} | Shadow_minL={metrics['a3_last_p1_min_log2_l']} "
        f"(m1={metrics['a3_last_m1_min_log2_l']}, gh_jmp={metrics['a3_last_p1_ghost_jump']}) | "
        f"Foil26(bare/small_c)={metrics['a4_bare_verdict']}({metrics['a4_bare_killed_count']})/"
        f"{metrics['a4_small_c_verdict']}({metrics['a4_small_c_killed_count']}) | "
        f"per_only={metrics['a4_periodic_filter_only']}"
    )
    print(
        _format_table(
            ["B", "D", "k", "mk", "wop/m", "tri/m", "op/m", "wop/cs", "d/tot", "d_cxl", "od_cxl", "phi_r", "mx_m"],
            [
                [
                    r["B"],
                    r["D"],
                    r["k"],
                    r["mode_k"],
                    r["w_op_over_main"],
                    r["tri_over_main"],
                    r["op_over_main"],
                    r["w_op_over_cs"],
                    r["diag_over_total"],
                    r["diag_cxl"],
                    r["offdiag_cxl"],
                    r["distinct_phi_ratio"],
                    r["max_phi_mult"],
                ]
                for r in metrics["audit1"]["rows"]
            ],
        )
    )
    print()
    print(
        _format_table(
            ["B", "al", "|C_B|", "cr_chi2", "bl_chi2", "cr_L1", "bl_L1", "bl_max", "arch_mx", "cxl", "b0", "bl-"],
            [
                [
                    r["B"],
                    r["alpha"],
                    r["n_bal"],
                    r["cram_chi2"],
                    r["bal_chi2"],
                    r["cram_wh_l1"],
                    r["bal_wh_l1"],
                    r["bal_wh_max"],
                    r["arch_max"],
                    r["bal_cxl"],
                    r["bal_box0"],
                    r["bal_boxlast_neg"],
                ]
                for r in metrics["audit2"]["rows"]
            ],
        )
    )
    print()
    print(
        _format_table(
            ["B", "L", "tL", "s+", "s-", "s5", "v2+", "mnL2+", "mnL2-", "nonp+", "hit_f", "gh_jmp"],
            [
                [
                    r["B"],
                    r["L"],
                    r["tree_l"],
                    r["p1_surv"],
                    r["m1_surv"],
                    r["f5_surv"],
                    r["p1_max_v2"],
                    r["p1_min_log2_l"],
                    r["m1_min_log2_l"],
                    r["p1_nonpos"],
                    r["p1_hit_frac"],
                    r["p1_ghost_jump"],
                ]
                for r in metrics["audit3"]["rows"]
            ],
        )
    )
    print()
    print(
        _format_table(
            ["sys", "np_2B", "np_4B", "np_6B", "np_8B", "bare_2B", "sc_2B", "sc_4B", "v2max"],
            [
                [
                    r["system"],
                    r["np_counts"][0],
                    r["np_counts"][1],
                    r["np_counts"][2],
                    r["np_counts"][3],
                    r["bare_np_pass"][0],
                    r["small_c_np_pass"][0],
                    r["small_c_np_pass"][1],
                    r["max_syr_v2"],
                ]
                for r in metrics["audit4"]["nonperiodic_rows"]
            ],
        )
    )


def dispatch_lab_sprint_a_command(args: argparse.Namespace) -> bool:
    """Execute sprint batch A command if matched, returning True if handled."""
    subcmd = args.lab_command
    if subcmd == "post-l2-sprint":
        cfg = PostL2SignedSprintConfig(max_bits=args.max_bits, max_ballot_bits=args.max_ballot_bits, max_extinct_bits=args.max_extinct_bits, seed=args.seed)
        emit_output(PostL2SignedSprintProbe().run(cfg).to_dict(), args.json, _print_lab_post_l2_sprint)
    elif subcmd == "bilinear-decoupling":
        cfg = BilinearDecouplingSprintConfig(max_bilin_n=args.max_bilin_n, max_ballot_bits=args.max_ballot_bits, max_census_bits=args.max_census_bits, seed=args.seed)
        emit_output(BilinearDecouplingSprintProbe().run(cfg).to_dict(), args.json, _print_lab_bilinear_decoupling)
    elif subcmd == "convergent-sprint":
        cfg = ConvergentLyapunovSprintConfig(max_bits=args.max_bits, seed=args.seed)
        emit_output(ConvergentLyapunovSprintProbe().run(cfg).to_dict(), args.json, _print_lab_convergent_sprint)
    elif subcmd == "ridout-halo":
        cfg = RidoutHaloExcisionConfig(max_bits=args.max_bits, alpha=args.alpha, beta=args.beta, gamma=args.gamma, delta=args.delta, seed=args.seed)
        emit_output(RidoutHaloExcisionProbe().run(cfg).to_dict(), args.json, _print_lab_ridout_halo)
    elif subcmd == "dual-3adic":
        cfg = DualThreeAdicTransferConfig(max_m=args.max_m, max_bits=args.max_bits, max_ham_t=args.max_ham_t, seed=args.seed)
        emit_output(DualThreeAdicTransferProbe().run(cfg).to_dict(), args.json, _print_lab_dual_3adic)
    elif subcmd == "halo-gauss":
        cfg = FullHaloGaussAutomatonConfig(max_bits=args.max_bits, max_auto_bits=args.max_auto_bits, max_delta=args.max_delta, seed=args.seed)
        emit_output(FullHaloGaussAutomatonProbe().run(cfg).to_dict(), args.json, _print_lab_halo_gauss)
    elif subcmd == "msb-shadow":
        cfg = MsbVdcShadowConfig(max_bits=args.max_bits, max_msb_bits=args.max_msb_bits, max_shadow_bits=args.max_shadow_bits, max_foil_bits=args.max_foil_bits, seed=args.seed)
        emit_output(MsbVdcShadowProbe().run(cfg).to_dict(), args.json, _print_lab_msb_shadow)
    elif subcmd == "bilin-walsh":
        cfg = BilinWalshShadowConfig(max_bits=args.max_bits, max_d=args.max_d, max_walsh_bits=args.max_walsh_bits, max_shadow_bits=args.max_shadow_bits, max_foil_bits=args.max_foil_bits, seed=args.seed)
        emit_output(BilinWalshShadowProbe().run(cfg).to_dict(), args.json, _print_lab_bilin_walsh)
    else:
        return False
    return True


# APAF Bioinformatics | cli_lab_sprints_a.py | Approved | 2026-12-19
