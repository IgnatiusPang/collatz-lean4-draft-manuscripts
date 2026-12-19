"""Wall 1 Lab post-L2 zero-Lean sprint CLI subcommands (DE-0241+)."""

from __future__ import annotations

import argparse
from typing import Dict

from .cli_framework import emit_output, format_table as _format_table
from .wall1_lab import (
    BurgessKummerComplexityConfig,
    BurgessKummerComplexityProbe,
    ChangPadeCoalescenceConfig,
    ChangPadeCoalescenceProbe,
    HaarLatticeEntropyConfig,
    HaarLatticeEntropyProbe,
    OddJacobiNewtonConfig,
    OddJacobiNewtonProbe,
    SignedTransportZsigmondyConfig,
    SignedTransportZsigmondyProbe,
)


def _print_lab_burgess_kummer_complexity(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Multiplicative-Dilation Burgess, Dual-Base Kummer, & F_2 Complexity Sprint "
        f"(exact_viols={metrics['exact_viols']}: "
        f"a1={a1['hj_iso_viols']}/{a1['wk_mellin_viols']}/{a1['f1a_conj_viols']}/{a1['burgess_ineq_viols']}, "
        f"a2={a2['k2_kummer_viols']}/{a2['k2_tele_viols']}/{a2['k3_kummer_viols']}/{a2['k3_tele_viols']}, "
        f"a3={a3['bm_rec_viols']}/{a3['hankel_bound_viols']}/{a3['periodic_bm_viols']}, "
        f"a4={a4['foil_kummer_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["B", "k", "top_cs", "|S|", "Burg_Hj", "Burg_Pr", "max_Hj", "max_3d", "max_Pr", "max_Im"],
            [
                [
                    r["b"],
                    r["k"],
                    f"{r['top_cs']:.5f}",
                    f"{r['abs_signed']:.5f}",
                    f"{r['burgess_hj_exact']:.5f}",
                    f"{r['burgess_pr_exact']:.5f}",
                    f"{r['max_hj_off']:.4f}",
                    f"{r['max_pow3_off']:.4f}",
                    f"{r['max_prime_off']:.4f}",
                    f"{r['max_im_ratio']:.2e}",
                ]
                for r in a1["cramer_bsub2_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["HalfB", "k", "top_cs", "|S|", "Burg_Hj", "Burg_Pr", "BalB", "Bal_cs", "Bal_Hj", "Bal_Pr"],
            [
                [
                    rh["b"],
                    rh["k"],
                    f"{rh['top_cs']:.5f}",
                    f"{rh['abs_signed']:.5f}",
                    f"{rh['burgess_hj_exact']:.5f}",
                    f"{rh['burgess_pr_exact']:.5f}",
                    rb["b"] if rb is not None else "-",
                    f"{rb['top_cs']:.5f}" if rb is not None else "-",
                    f"{rb['burgess_hj_exact']:.5f}" if rb is not None else "-",
                    f"{rb['burgess_pr_exact']:.5f}" if rb is not None else "-",
                ]
                for rh, rb in zip(
                    a1["cramer_half_rows"],
                    list(a1["ballot_bsub2_rows"]) + [None] * max(0, len(a1["cramer_half_rows"]) - len(a1["ballot_bsub2_rows"])),
                )
            ],
        )
    )
    f5 = a1["f5_row"]
    print(
        f"F5@B={f5['b']}(k={f5['k']}): top_cs={f5['top_cs']:.5f} | Burg_Hj={f5['burgess_hj_exact']:.5f} | "
        f"Burg_Pr={f5['burgess_pr_exact']:.5f} | max_Hj={f5['max_hj_off']:.4f}"
    )
    print(
        _format_table(
            ["B", "surv", "ds2", "k3_nz", "s2_den", "s3_den", "s2_drift", "s3_drift", "k2_self"],
            [
                [
                    r["b"],
                    r["surv"],
                    f"{r['mean_ds2']:.4f}",
                    f"{r['k3_nz_frac']:.4f}",
                    f"{r['mean_s2_den']:.4f}",
                    f"{r['mean_s3_den']:.4f}",
                    f"{r['mean_s2_drift']:+.4f}",
                    f"{r['mean_s3_drift']:+.4f}",
                    f"{r['mean_k2_self']:.4f}",
                ]
                for r in a2["b_rows"]
            ],
        )
    )
    print(
        _format_table(
            [f"Kummer@{a2['cmp_bits']}", "surv", "ds2", "k3_nz", "s2_den", "s3_den", "s2_drift", "s3_drift", "k2_self"],
            [
                [
                    name,
                    row["surv"],
                    f"{row['mean_ds2']:.4f}",
                    f"{row['k3_nz_frac']:.4f}",
                    f"{row['mean_s2_den']:.4f}",
                    f"{row['mean_s3_den']:.4f}",
                    f"{row['mean_s2_drift']:+.4f}",
                    f"{row['mean_s3_drift']:+.4f}",
                    f"{row['mean_k2_self']:.4f}",
                ]
                for name, row in a2["system_rows"].items()
            ],
        )
    )
    print(
        _format_table(
            ["B", "L", "surv", "Lbm/L", "min_Lbm/L", "Hankel/L", "D_Sturm", "le2%", "p4", "xor_diff"],
            [
                [
                    r["b"],
                    r["l"],
                    r["count"],
                    f"{r['mean_lbm_ratio']:.4f}",
                    f"{r['min_lbm_ratio']:.4f}",
                    f"{r['mean_hankel_ratio']:.4f}",
                    f"{r['mean_delta_sturm']:.3f}",
                    f"{100.0 * r['le2_sturm_frac']:.1f}%",
                    f"{r['mean_p4']:.3f}",
                    f"{r['mean_xor_diff']:.4f}",
                ]
                for r in a3["b_rows"]
            ],
        )
    )
    uc = a3["unif_c12_row"]
    print(
        f"Unif_C12(cnt={uc['count']}): Lbm/L={uc['mean_lbm_ratio']:.4f}, Hankel/L={uc['mean_hankel_ratio']:.4f}, "
        f"D_Sturm={uc['mean_delta_sturm']:.3f}, le2={100.0 * uc['le2_sturm_frac']:.1f}%, p4={uc['mean_p4']:.3f}"
    )
    print(
        _format_table(
            [f"Sym@{a3['cmp_bits']}", "surv", "Lbm/L", "Hankel/L", "D_Sturm", "le2%", "p4", "xor_diff"],
            [
                [
                    name,
                    row["count"],
                    f"{row['mean_lbm_ratio']:.4f}",
                    f"{row['mean_hankel_ratio']:.4f}",
                    f"{row['mean_delta_sturm']:.3f}",
                    f"{100.0 * row['le2_sturm_frac']:.1f}%",
                    f"{row['mean_p4']:.3f}",
                    f"{row['mean_xor_diff']:.4f}",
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


def _print_lab_odd_jacobi_newton(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Odd-Character Sign-Asymmetry, Jacobi/Smoothness, & Hensel-Newton Sprint "
        f"(exact_viols={metrics['exact_viols']}: "
        f"a1={a1['re_zero_viols']}/{a1['mellin_id_viols']}/{a1['f1a_flip_viols']}/"
        f"{a1['eo_parseval_viols']}/{a1['win_odd_viols']}/{a1['phys_split_viols']}, "
        f"a2={a2['jacobi_3p1_viols']}/{a2['jacobi_3m1_viols']}/{a2['jacobi_gen_viols']}/{a2['jacobi_global_viols']}, "
        f"a3={a3['eval_viols']}/{a3['hensel_odd_viols']}/{a3['hensel_lift_viols']}/"
        f"{a3['descartes_viols']}/{a3['jensen_viols']}/{a3['np2_slope_viols']}, "
        f"a4={a4['foil_exact_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["B", "k", "im%", "maxImM", "top_cs", "CS_even", "CS_odd", "|W_odd|", "P_odd", "P_odd/CS"],
            [
                [
                    r["b"],
                    r["k"],
                    f"{100.0 * r['im_share']:.2f}%",
                    f"{r['max_im_m_ratio']:.4f}",
                    f"{r['top_cs']:.5f}",
                    f"{r['cs_even']:.5f}",
                    f"{r['cs_odd']:.5f}",
                    f"{r['abs_win_odd']:.5f}",
                    f"{r['p_box_odd']:+.2e}",
                    f"{r['p_odd_over_cs_odd']:.4f}",
                ]
                for r in a1["cramer_bsub2_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["HalfB", "k", "im%", "CS_odd", "|W_odd|", "maxImM", "BalB", "Bal_im%", "Bal_CS_odd", "Bal_W_odd"],
            [
                [
                    rh["b"],
                    rh["k"],
                    f"{100.0 * rh['im_share']:.2f}%",
                    f"{rh['cs_odd']:.5f}",
                    f"{rh['abs_win_odd']:.5f}",
                    f"{rh['max_im_m_ratio']:.4f}",
                    rb["b"] if rb is not None else "-",
                    f"{100.0 * rb['im_share']:.2f}%" if rb is not None else "-",
                    f"{rb['cs_odd']:.5f}" if rb is not None else "-",
                    f"{rb['abs_win_odd']:.5f}" if rb is not None else "-",
                ]
                for rh, rb in zip(
                    a1["cramer_half_rows"],
                    list(a1["ballot_bsub2_rows"]) + [None] * max(0, len(a1["cramer_half_rows"]) - len(a1["ballot_bsub2_rows"])),
                )
            ],
        )
    )
    f5 = a1["f5_row"]
    print(
        f"F5@B={f5['b']}(k={f5['k']}): im%={100.0 * f5['im_share']:.2f}% | top_cs={f5['top_cs']:.5f} | "
        f"CS_odd={f5['cs_odd']:.5f} | maxImM={f5['max_im_m_ratio']:.4f}"
    )
    print(
        _format_table(
            ["B", "surv", "3p1_match", "Liou", "Chowla", "Sqf", "Smooth"],
            [
                [
                    r["b"],
                    r["surv"],
                    f"{100.0 * r['law3p1_match']:.1f}%",
                    f"{r['mean_liou']:+.4f}",
                    f"{r['mean_chowla']:+.4f}",
                    f"{r['mean_sqf']:.4f}",
                    f"{r['mean_smooth']:.4f}",
                ]
                for r in a2["b_rows"]
            ],
        )
    )
    print(
        _format_table(
            [f"Jacobi@{a2['cmp_bits']}", "surv", "3p1_match", "Liou", "Chowla", "Sqf", "Smooth"],
            [
                [
                    name,
                    row["surv"],
                    f"{100.0 * row['law3p1_match']:.1f}%",
                    f"{row['mean_liou']:+.4f}",
                    f"{row['mean_chowla']:+.4f}",
                    f"{row['mean_sqf']:.4f}",
                    f"{row['mean_smooth']:.4f}",
                ]
                for name, row in a2["system_rows"].items()
            ],
        )
    )
    print(
        _format_table(
            ["B", "L", "count", "NP2_verts", "NP2_area", "max_slp", "Mahler_ex"],
            [
                [
                    r["b"],
                    r["l"],
                    r["count"],
                    f"{r['mean_verts']:.3f}",
                    f"{r['mean_area']:.3f}",
                    f"{r['mean_max_slope']:.3f}",
                    f"{r['mean_mahler_ex']:+.6f}",
                ]
                for r in a3["b_rows"]
            ],
        )
    )
    uc = a3["unif_c12_row"]
    print(
        f"Unif_C12(cnt={uc['count']}): NP2_verts={uc['mean_verts']:.3f}, "
        f"NP2_area={uc['mean_area']:.3f}, max_slp={uc['mean_max_slope']:.3f}"
    )
    print(
        _format_table(
            [f"Poly@{a3['cmp_bits']}", "count", "NP2_verts", "NP2_area", "max_slp", "Mahler_ex", "r+/a"],
            [
                [
                    name,
                    row["count"],
                    f"{row['mean_verts']:.3f}",
                    f"{row['mean_area']:.3f}",
                    f"{row['mean_max_slope']:.3f}",
                    f"{row['mean_mahler_ex']:+.6f}",
                    f"{row['mean_r_plus_ratio']:.5f}",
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


def _print_lab_signed_transport_zsigmondy(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Signed Optimal Transport, Zsigmondy E_t Collisions, & Critical Extinction Sprint "
        f"(exact_viols={metrics['exact_viols']}: "
        f"a1={a1['ifft_prob_viols']}/{a1['eo_rec_viols']}/{a1['f1a_antisym_viols']}/"
        f"{a1['tv_bound_viols']}/{a1['w1_arch_dual_viols']}/{a1['w1_2adic_dual_viols']}, "
        f"a2={a2['diff_eq_viols']}/{a2['pos_gap_viols']}/{a2['gcd_et_lock_viols']}/{a2['prime_return_div_viols']}, "
        f"a3={a3['pos_lag_viols']}/{a3['overshoot_iff_viols']}/{a3['dp_expect_viols']}, "
        f"a4={a4['foil_exact_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["B", "k", "TV", "W1_R", "W1_2adic", "KR_2^k", "Gap/mn", "pump%", "oddL2%"],
            [
                [
                    r["b"],
                    r["k"],
                    f"{r['tv']:.5f}",
                    f"{r['w1_arch']:.6f}",
                    f"{r['w1_2adic']:.5f}",
                    f"{r['kr_arch_2k']:.4f}",
                    f"{r['box_gap_main']:.5f}",
                    f"{100.0 * r['pump_share']:.2f}%",
                    f"{100.0 * r['odd_l2_share']:.2f}%",
                ]
                for r in a1["cramer_bsub2_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["HalfB", "k", "W1_R", "W1_2adic", "KR_2^k", "BalB", "Bal_TV", "Bal_W1R", "Bal_W1_2", "Bal_KR"],
            [
                [
                    rh["b"],
                    rh["k"],
                    f"{rh['w1_arch']:.6f}",
                    f"{rh['w1_2adic']:.5f}",
                    f"{rh['kr_arch_2k']:.4f}",
                    rb["b"] if rb is not None else "-",
                    f"{rb['tv']:.5f}" if rb is not None else "-",
                    f"{rb['w1_arch']:.6f}" if rb is not None else "-",
                    f"{rb['w1_2adic']:.5f}" if rb is not None else "-",
                    f"{rb['kr_arch_2k']:.4f}" if rb is not None else "-",
                ]
                for rh, rb in zip(
                    a1["cramer_half_rows"],
                    list(a1["ballot_bsub2_rows"]) + [None] * max(0, len(a1["cramer_half_rows"]) - len(a1["ballot_bsub2_rows"])),
                )
            ],
        )
    )
    f5 = a1["f5_row"]
    print(
        f"F5@B={f5['b']}(k={f5['k']}): TV={f5['tv']:.5f} | W1_R={f5['w1_arch']:.6f} | "
        f"W1_2={f5['w1_2adic']:.5f} | KR_2^k={f5['kr_arch_2k']:.4f} | pump={100.0 * f5['pump_share']:.2f}%"
    )
    print(
        _format_table(
            ["Zsig_B", "surv", "gcd_sat", "max_sat", "ord_xL", "idx_2a", "ord_EL", "P+EL_r", "coll", "rand"],
            [
                [
                    r["b"],
                    r["surv"],
                    f"{r['mean_gcd_sat']:.4f}",
                    f"{r['max_gcd_sat']:.4f}",
                    f"{r['mean_ord_xL']:.4f}",
                    f"{r['mean_idx_2a']:.3f}",
                    f"{r['mean_ord_EL']:.4f}",
                    f"{r['pmax_EL_ratio']:.4f}",
                    f"{r['coll_rate']:.4f}",
                    f"{r['rand_coll']:.4f}",
                ]
                for r in a2["b_rows"]
            ],
        )
    )
    print(
        _format_table(
            [f"Map@B{a2['foil_bit']}", "surv", "gcd_sat", "max_sat", "ord_xL", "idx_2a", "ord_EL", "coll", "rand"],
            [
                [
                    r["system"],
                    r["surv"],
                    f"{r['mean_gcd_sat']:.4f}",
                    f"{r['max_gcd_sat']:.4f}",
                    f"{r['mean_ord_xL']:.4f}",
                    f"{r['mean_idx_2a']:.3f}",
                    f"{r['mean_ord_EL']:.4f}",
                    f"{r['coll_rate']:.4f}",
                    f"{r['rand_coll']:.4f}",
                ]
                for r in a2["map_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["Ext_B", "seeds", "L_ext/B", "surv(2B..21B)", "obs/exp(2B..8B)", "lag>0%", "coal", "late_v2"],
            [
                [
                    r["b"],
                    r["seeds"],
                    f"{r['l_ext_over_b']:.2f}",
                    r["surv_vec"],
                    r["obs_over_exp"],
                    f"{100.0 * r['lag_gt0_frac']:.2f}%",
                    f"{r['coal_ratio']:.4f}",
                    f"{r['mean_late_v2']:.3f}",
                ]
                for r in a3["b_rows"]
            ],
        )
    )
    print(
        _format_table(
            [f"ExtMap@B{a3['foil_bit']}", "L_ext/B", "surv(2B..21B)", "obs/exp(2B..8B)", "lag>0%", "lag<0%", "coal", "glide"],
            [
                [
                    r["system"],
                    f"{r['l_ext_over_b']:.2f}",
                    r["surv_vec"],
                    r["obs_over_exp"],
                    f"{100.0 * r['lag_gt0_frac']:.2f}%",
                    f"{100.0 * r['lag_lt0_frac']:.2f}%",
                    f"{r['coal_ratio']:.4f}",
                    f"{r['mean_glide_bits']:.3f}",
                ]
                for r in a3["map_rows"]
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
            ["map", "np(2B,4B,6B,8B,21B)", "bare_pass", "unit_pass"],
            [
                [r["system"], r["np_counts"], r["bare_np_pass"], r["unit_np_pass"]]
                for r in a4["nonperiodic_rows"]
            ],
        )
    )


def _print_lab_chang_pade_coalescence(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Chang-Riesz, Croot-Sisask L2/L4, 2-Adic Pade, & Coalescence Sprint "
        f"(exact_viols={metrics['exact_viols']}: "
        f"a1={a1['riesz_norm_viols']}/{a1['chang_kl_viols']}/{a1['add_energy_viols']}/"
        f"{a1['mult_energy_viols']}/{a1['conv_parseval_viols']}/{a1['cs_l4_fft_viols']}, "
        f"a2={a2['det_viols']}/{a2['cong_viols']}/{a2['mink_viols']}/{a2['lock_in_viols']}/{a2['cf_recon_viols']}, "
        f"a3={a3['preimage_law_viols']}/{a3['odd_step_indeg2_viols']}/{a3['euler_forest_viols']}/{a3['leaf_merge_viols']}, "
        f"a4={a4['foil_exact_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["Regime", "B", "k", "|Lam|", "D", "Riesz/KL", "E+/L^2", "Ex/L^2", "Ex/E+", "AP2", "AP4", "sgnAP2", "rawMax", "csMax"],
            [
                [
                    r["regime"],
                    r["b"],
                    r["k"],
                    r["lambda_size"],
                    r["diss_dim"],
                    f"{r['riesz_kl_ratio']:.4f}",
                    f"{r['add_norm']:.2f}",
                    f"{r['mult_norm']:.2f}",
                    f"{r['mult_add_ratio']:.4f}",
                    f"{r['ap2_frac']:.4f}",
                    f"{r['ap4_frac']:.4f}",
                    f"{r['sgn_ap2_frac']:.4f}",
                    f"{r['raw_box_max']:.4f}",
                    f"{r['cs_smooth_max']:.4f}",
                ]
                for r in (a1["cramer_b2_rows"] + a1["cramer_half_rows"][-2:] + a1["ballot_b2_rows"] + a1["f5_rows"])
            ],
        )
    )
    print(
        _format_table(
            ["Pade_B", "surv", "tLock/2B", "lock@2B%", "gap2B", "gap2B+4", "Khinchin", "GK_a=1", "max_a", "inSh%"],
            [
                [
                    r["b"],
                    r["surv"],
                    f"{r['t_lock_over_2b']:.4f}",
                    f"{100.0 * r['lock_at_2b_frac']:.2f}%",
                    f"{r['mean_gap_2b']:.3f}",
                    f"{r['mean_gap_2b4']:.3f}",
                    f"{r['khinchin_gm']:.4f}",
                    f"{r['gk_a1_frac']:.4f}",
                    r["max_cf_a"],
                    f"{100.0 * r['in_shell_pole_frac']:.1f}%",
                ]
                for r in a2["b_rows"]
            ],
        )
    )
    print(
        f"UnifPoleDens(B<=6): {a2['uniform_int_pole_dens']} | Foil3_ghost(|q|>1/offShell): {100.0 * a2['foil3_ghost_q_gt_1_frac']:.1f}% | "
        f"Ghosts: {a2['ghost_rows']}"
    )
    print(
        _format_table(
            [f"PadeMap@B{a2['foil_bit']}", "surv", "tLock/2B", "lock@2B%", "gap2B+4", "Khinchin", "GK_a=1", "inSh%"],
            [
                [
                    r["system"],
                    r["surv"],
                    f"{r['t_lock_over_2b']:.4f}",
                    f"{100.0 * r['lock_at_2b_frac']:.2f}%",
                    f"{r['mean_gap_2b4']:.3f}",
                    f"{r['khinchin_gm']:.4f}",
                    f"{r['gk_a1_frac']:.4f}",
                    f"{100.0 * r['in_shell_pole_frac']:.1f}%",
                ]
                for r in a2["map_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["Forest_B", "surv", "nodes", "roots", "hiMerge%", "roots/surv", "maxClus", "Strahler", "mAlt/B", "inDeg2%"],
            [
                [
                    r["b"],
                    r["surv"],
                    r["nodes"],
                    r["roots"],
                    f"{100.0 * r['hi_merge_frac']:.2f}%",
                    f"{r['roots_per_surv']:.4f}",
                    r["max_cluster"],
                    r["strahler"],
                    f"{r['merge_alt_over_b']:.4f}",
                    f"{100.0 * r['indeg2_frac']:.2f}%",
                ]
                for r in a3["b_rows"]
            ],
        )
    )
    print(
        _format_table(
            [f"ForestMap@B{a3['foil_bit']}", "surv", "nodes", "roots", "hiMerge%", "maxClus", "Strahler", "inDeg2%", "cycSurv"],
            [
                [
                    r["system"],
                    r["surv"],
                    r["nodes"],
                    r["roots"],
                    f"{100.0 * r['hi_merge_frac']:.2f}%",
                    r["max_cluster"],
                    r["strahler"],
                    f"{100.0 * r['indeg2_frac']:.2f}%",
                    r["cyc_surv"],
                ]
                for r in a3["map_rows"]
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
            ["map", "np(2B,4B,6B,8B,21B)", "bare_pass", "unit_pass"],
            [
                [r["system"], r["np_counts"], r["bare_np_pass"], r["unit_np_pass"]]
                for r in a4["nonperiodic_rows"]
            ],
        )
    )


def _print_lab_haar_lattice_entropy(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Haar/Zak Phase-Space, Word Solution Lattice, & Mutual-Info/LZ76 Sprint "
        f"(exact_viols={metrics['exact_viols']}: "
        f"a1={a1['haar_parseval_viols']}/{a1['haar_telescope_viols']}/{a1['haar_besov_maj_viols']}/"
        f"{a1['zak_plancherel_viols']}/{a1['zak_f1a_refl_viols']}/{a1['zak_poisson_viols']}, "
        f"a2={a2['det_viols']}/{a2['cong_viols']}/{a2['mink_viols']}/{a2['early_lock_viols']}/{a2['index2_step_viols']}, "
        f"a3={a3['prefix_bijection_viols']}/{a3['info_id_viols']}/{a3['lz76_recon_viols']}/{a3['msb_bin_sum_viols']}, "
        f"a4={a4['foil_exact_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            ["Regime", "B", "k", "jZak", "topHaar%", "BesovMaj", "rawMax", "sgnBesov", "sgnMax", "ZakCoh", "ZakSRk", "sgnSRk"],
            [
                [
                    r["regime"],
                    r["b"],
                    r["k"],
                    r["j_zak"],
                    f"{100.0 * r['haar_top_share']:.2f}%",
                    f"{r['besov_maj']:.4f}",
                    f"{r['raw_box_max']:.4f}",
                    f"{r['sgn_besov_maj']:.4f}",
                    f"{r['sgn_box_max']:.4f}",
                    f"{r['zak_coh']:.4f}",
                    f"{r['zak_srank']:.2f}",
                    f"{r['sgn_zak_srank']:.2f}",
                ]
                for r in (a1["cram_b2_rows"] + a1["cram_half_rows"][-2:] + a1["bal_b2_rows"] + a1["f5_rows"])
            ],
        )
    )
    print(
        _format_table(
            ["WordLat_B", "surv", "lam1^2@2B", "HermGap2B", "lock@B+4%", "Q1Unit%", "cRec%"],
            [
                [
                    r["b"],
                    r["surv"],
                    f"{r['mean_lam1_sq_2b']:.4f}",
                    f"{r['mean_hermite_gap_2b']:.4f}",
                    f"{100.0 * r['early_lock_b4_frac']:.2f}%",
                    f"{100.0 * r['q1_unit_lock_frac']:.2f}%",
                    f"{100.0 * r['c_recover_frac']:.2f}%",
                ]
                for r in a2["b_rows"]
            ],
        )
    )
    print(
        f"UnifC2B_Q1_Q4(B<=6): {a2['uniform_lattice_dens']} | Foil3_sep: {100.0 * a2['foil3_ghost_sep_frac']:.1f}% | "
        f"Ghosts: {a2['ghost_rows']}"
    )
    print(
        _format_table(
            [f"LatMap@B{a2['foil_bit']}", "surv", "lam1^2@2B", "HermGap2B", "lock@B+4%", "Q1Unit%", "cRec%"],
            [
                [
                    r["system"],
                    r["surv"],
                    f"{r['mean_lam1_sq_2b']:.4f}",
                    f"{r['mean_hermite_gap_2b']:.4f}",
                    f"{100.0 * r['early_lock_b4_frac']:.2f}%",
                    f"{100.0 * r['q1_unit_lock_frac']:.2f}%",
                    f"{100.0 * r['c_recover_frac']:.2f}%",
                ]
                for r in a2["map_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["MI_LZ_B", "surv", "H(W1)", "H(W2)", "H(W1|W2)", "W2Uniq%", "LZ_norm", "h1", "h4", "Hi/Lo", "I(MSB,mL)", "I(MSB,w4)", "I(LSB,w4)"],
            [
                [
                    r["b"],
                    r["surv"],
                    f"{r['h_w1']:.4f}",
                    f"{r['h_w2']:.4f}",
                    f"{r['h_w1_given_w2']:.4f}",
                    f"{100.0 * r['w2_uniq_frac']:.1f}%",
                    f"{r['mean_lz_norm']:.4f}",
                    f"{r['h1']:.4f}",
                    f"{r['h4']:.4f}",
                    f"{r['hi_lo_msb_ratio']:.4f}",
                    f"{r['mi_msb2_mL']:.4f}",
                    f"{r['mi_msb2_wB4']:.4f}",
                    f"{r['mi_lsb2_wB4']:.4f}",
                ]
                for r in a3["b_rows"]
            ],
        )
    )
    print(
        f"Uniform C_{2 * a3['unif_b']}: LZ_norm={a3['unif_lz_norm']:.4f}, h1={a3['unif_h1']:.4f}, h4={a3['unif_h4']:.4f}"
    )
    print(
        _format_table(
            [f"MI_Map@B{a3['foil_bit']}", "surv", "H(W2)", "H(W1|W2)", "LZ_norm", "h1", "h4", "Hi/Lo", "I(MSB,mL)", "I(MSB,w4)", "I(LSB,w4)"],
            [
                [
                    r["system"],
                    r["surv"],
                    f"{r['h_w2']:.4f}",
                    f"{r['h_w1_given_w2']:.4f}",
                    f"{r['mean_lz_norm']:.4f}",
                    f"{r['h1']:.4f}",
                    f"{r['h4']:.4f}",
                    f"{r['hi_lo_msb_ratio']:.4f}",
                    f"{r['mi_msb2_mL']:.4f}",
                    f"{r['mi_msb2_wB4']:.4f}",
                    f"{r['mi_lsb2_wB4']:.4f}",
                ]
                for r in a3["map_rows"]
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
            ["map", "np(2B,4B,6B,8B,21B)", "bare_pass", "unit_pass"],
            [
                [r["system"], r["np_counts"], r["bare_np_pass"], r["unit_np_pass"]]
                for r in a4["nonperiodic_rows"]
            ],
        )
    )


def register_lab_sprint_d_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register post-DE-0240 Wall 1 sprint CLI commands onto `cbr.py lab`."""
    p_bkc = lab_sub.add_parser(
        "burgess-kummer-complexity",
        help="Run multiplicative-dilation Burgess, dual-base Kummer carry, & F_2 complexity sprint",
    )
    p_bkc.add_argument("--max-bits", type=int, default=14)
    p_bkc.add_argument("--max-ballot-bits", type=int, default=12)
    p_bkc.add_argument("--max-foil-bits", type=int, default=12)
    p_bkc.add_argument("--seed", type=int, default=20261219)
    p_bkc.add_argument("--json", action="store_true")

    p_ojn = lab_sub.add_parser(
        "odd-jacobi-newton",
        help="Run odd-char sign-asymmetry, Syracuse Jacobi/smoothness, & Hensel-Newton sprint",
    )
    p_ojn.add_argument("--max-bits", type=int, default=14)
    p_ojn.add_argument("--max-ballot-bits", type=int, default=12)
    p_ojn.add_argument("--max-foil-bits", type=int, default=12)
    p_ojn.add_argument("--fft-size", type=int, default=128)
    p_ojn.add_argument("--seed", type=int, default=20261219)
    p_ojn.add_argument("--json", action="store_true")

    p_stz = lab_sub.add_parser(
        "signed-transport-zsigmondy",
        help="Run signed optimal transport, Zsigmondy E_t collision, & critical extinction sprint",
    )
    p_stz.add_argument("--max-bits", type=int, default=14)
    p_stz.add_argument("--max-ballot-bits", type=int, default=12)
    p_stz.add_argument("--max-foil-bits", type=int, default=12)
    p_stz.add_argument("--max-mult", type=int, default=21)
    p_stz.add_argument("--seed", type=int, default=20261219)
    p_stz.add_argument("--json", action="store_true")

    p_cpc = lab_sub.add_parser(
        "chang-pade-coalescence",
        help="Run Chang-Riesz/Croot-Sisask, 2-adic Pade lattice/CF, & coalescence-forest sprint",
    )
    p_cpc.add_argument("--max-bits", type=int, default=14)
    p_cpc.add_argument("--max-ballot-bits", type=int, default=12)
    p_cpc.add_argument("--max-foil-bits", type=int, default=12)
    p_cpc.add_argument("--seed", type=int, default=20261219)
    p_cpc.add_argument("--json", action="store_true")

    p_hle = lab_sub.add_parser(
        "haar-lattice-entropy",
        help="Run Haar/Zak phase-space, word-only solution lattice, & MI/LZ76 sprint",
    )
    p_hle.add_argument("--max-bits", type=int, default=14)
    p_hle.add_argument("--max-ballot-bits", type=int, default=12)
    p_hle.add_argument("--max-foil-bits", type=int, default=12)
    p_hle.add_argument("--seed", type=int, default=20261219)
    p_hle.add_argument("--json", action="store_true")


def dispatch_lab_sprint_d_command(args: argparse.Namespace) -> bool:
    """Execute sprint batch D command if matched, returning True if handled."""
    if args.lab_command == "burgess-kummer-complexity":
        cfg = BurgessKummerComplexityConfig(
            max_bits=args.max_bits,
            max_ballot_bits=args.max_ballot_bits,
            max_foil_bits=args.max_foil_bits,
            seed=args.seed,
        )
        emit_output(
            BurgessKummerComplexityProbe().run(cfg).to_dict(),
            args.json,
            _print_lab_burgess_kummer_complexity,
        )
        return True
    if args.lab_command == "odd-jacobi-newton":
        cfg = OddJacobiNewtonConfig(
            max_bits=args.max_bits,
            max_ballot_bits=args.max_ballot_bits,
            max_foil_bits=args.max_foil_bits,
            fft_size=args.fft_size,
            seed=args.seed,
        )
        emit_output(
            OddJacobiNewtonProbe().run(cfg).to_dict(),
            args.json,
            _print_lab_odd_jacobi_newton,
        )
        return True
    if args.lab_command == "signed-transport-zsigmondy":
        cfg = SignedTransportZsigmondyConfig(
            max_bits=args.max_bits,
            max_ballot_bits=args.max_ballot_bits,
            max_foil_bits=args.max_foil_bits,
            max_mult=args.max_mult,
            seed=args.seed,
        )
        emit_output(
            SignedTransportZsigmondyProbe().run(cfg).to_dict(),
            args.json,
            _print_lab_signed_transport_zsigmondy,
        )
        return True
    if args.lab_command == "chang-pade-coalescence":
        cfg = ChangPadeCoalescenceConfig(
            max_bits=args.max_bits,
            max_ballot_bits=args.max_ballot_bits,
            max_foil_bits=args.max_foil_bits,
            seed=args.seed,
        )
        emit_output(
            ChangPadeCoalescenceProbe().run(cfg).to_dict(),
            args.json,
            _print_lab_chang_pade_coalescence,
        )
        return True
    if args.lab_command == "haar-lattice-entropy":
        cfg = HaarLatticeEntropyConfig(
            max_bits=args.max_bits,
            max_ballot_bits=args.max_ballot_bits,
            max_foil_bits=args.max_foil_bits,
            seed=args.seed,
        )
        emit_output(
            HaarLatticeEntropyProbe().run(cfg).to_dict(),
            args.json,
            _print_lab_haar_lattice_entropy,
        )
        return True
    return False


# APAF Bioinformatics | cli_lab_sprints_d.py | Approved | 2026-12-19
