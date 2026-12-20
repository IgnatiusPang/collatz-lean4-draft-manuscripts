"""Wall 1 Lab post-L2 zero-Lean sprint CLI subcommands (DE-0246+)."""

from __future__ import annotations

import argparse
from typing import Dict

from .cli_framework import ArgSpec, CliCommandRegistry, ProbeSubcommandSpec, emit_output, format_table as _format_table
from .wall1_lab import (
    CascadeBhargavaSupercritConfig,
    CascadeBhargavaSupercritProbe,
    RealMellinKrasikovConfig,
    RealMellinKrasikovProbe,
    WuHorizonRecordConfig,
    WuHorizonRecordProbe,
)


def _print_lab_cascade_bhargava_supercrit(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab m-Stratified Cascade, Bhargava-Coppersmith LLL, & Super-Critical Record Sprint "
        f"(exact_viols={metrics['exact_viols']}: "
        f"a1={a1['parseval_viols']}/{a1['c_density_inv_viols']}/{a1['strat_cs_viols']}/{a1['atom_lb_viols']}, "
        f"a2={a2['bhargava_div_viols']}/{a2['bhargava_f1a_iso_viols']}/{a2['odd_legendre_viols']}/"
        f"{a2['coppersmith_diag_viols']}/{a2['hg_lll_valid_viols']}/{a2['rel_lll_eval_viols']}, "
        f"a3={a3['tree_gen_viols']}/{a3['shell_sum_viols']}/{a3['neg_pole_viols']}/"
        f"{a3['c_dict_viols']}/{a3['record_mono_viols']}, "
        f"a4={a4['foil_exact_viols']}/{a4['subcrit_false_pos']}/{a4['synth_foil3_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        _format_table(
            [f"AtomB={a1['top_b']}", "k", "k/B", "|C_B|", "maxCnt", "atomLB", "maxBoxD"],
            [
                [
                    r["b"],
                    r["k"],
                    f"{r['k_over_b']:.3f}",
                    r["n_words"],
                    r["max_cnt"],
                    f"{r['atom_lb']:.4f}",
                    f"{r['max_box_dens']:.4f}",
                ]
                for r in a1["atom_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["CasB", "theta", "N1", "a1", "R1cap", "R1act", "R1dst", "minCap", "maxDst", "endN", "L/B", "Nfin"],
            [
                [
                    r["b"],
                    f"{r['theta']:.2f}",
                    r["init_n"],
                    f"{r['init_alpha']:.3f}" if r["init_alpha"] is not None else "-",
                    f"{r['r1_gamma_cap']:.4f}" if r["r1_gamma_cap"] is not None else "-",
                    f"{r['r1_actual']:.4f}" if r["r1_actual"] is not None else "-",
                    f"{r['r1_dist']:.3f}" if r["r1_dist"] is not None else "-",
                    f"{r['min_gamma_cap']:.4f}",
                    f"{r['max_mean_dist']:.3f}",
                    r["endgame_n"],
                    f"{r['final_l_over_b']:.2f}",
                    r["final_n"],
                ]
                for r in a1["cascade_rows"]
            ],
        )
    )
    print(
        _format_table(
            [f"Cas@{a1['foil_bit']}", "N1", "a1", "R1cap", "R1act", "R1dst", "minCap", "endN", "L/B", "Nfin"],
            [
                [
                    r["system"],
                    r["init_n"],
                    f"{r['init_alpha']:.3f}" if r["init_alpha"] is not None else "-",
                    f"{r['r1_gamma_cap']:.4f}" if r["r1_gamma_cap"] is not None else "-",
                    f"{r['r1_actual']:.4f}" if r["r1_actual"] is not None else "-",
                    f"{r['r1_dist']:.3f}" if r["r1_dist"] is not None else "-",
                    f"{r['min_gamma_cap']:.4f}",
                    r["endgame_n"],
                    f"{r['final_l_over_b']:.2f}",
                    r["final_n"],
                ]
                for r in a1["map_rows"]
            ],
        )
    )
    print(f"Note: {a1['lsb_msb_note']}")
    print(
        _format_table(
            ["BhargL", "|Z_p1|", "|Z_f5|", "deg", "p1Rate", "f5Rate", "oddRate", "dHG", "bHG", "hgRatio", "log2HG"],
            [
                [
                    r["l_val"],
                    r["n_p1"],
                    r["n_f5"],
                    r["deg_p1"],
                    f"{r['p1_rate']:.4f}",
                    f"{r['f5_rate']:.4f}",
                    f"{r['odd_rate']:.4f}",
                    r["d_hg"],
                    r["b_hg"],
                    f"{r['hg_ratio']:.3f}",
                    f"{r['hg_log2_ratio']:+.2f}",
                ]
                for r in a2["bh_rows"]
            ],
        )
    )
    print(f"Cantor asymptotic limit (2^H2 - 1)^-1 = {a2['cantor_limit']:.6f} | min_hg_ratio = {a2['min_hg_ratio']:.4f}")
    print(
        _format_table(
            ["RelSys", "B", "d", "x0", "exact?", "L2norm", "MinkFl", "MinkRat"],
            [
                [
                    r["system"],
                    r["b"],
                    r["d"],
                    r["x0"],
                    r["exact_rel"],
                    f"{r['l2_norm']:.3f}",
                    f"{r['mink_floor']:.3f}",
                    f"{r['mink_ratio']:.4f}",
                ]
                for r in a2["rel_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["ExactL", "|C_L|", "2^L/|C|", "mu+1", "mu-1", "mu-1>=3", "gapRat"],
            [
                [
                    r["l_val"],
                    r["n_words"],
                    f"{r['poisson_scale']:.2f}",
                    r["mu_plus"],
                    r["mu_minus"],
                    r["mu_minus_ge3"] if r["mu_minus_ge3"] is not None else "-",
                    f"{r['gap_ratio']:.4f}",
                ]
                for r in a3["level_rows"]
            ],
        )
    )
    print(
        _format_table(
            [f"Sh@{a3['last_exact_l']}", "M", "zeros", "h1", "h2", "h3+", "mean", "fano", "maxOcc", "kMin"],
            [
                [
                    r["b"],
                    r["m_shells"],
                    r["zero_shells"],
                    r["hist_1"],
                    r["hist_2"],
                    r["hist_3p"],
                    f"{r['mean']:.5f}",
                    f"{r['fano']:.4f}",
                    r["max_occ"],
                    r["k_min"] if r["k_min"] is not None else "-",
                ]
                for r in a3["shell_rows"]
            ],
        )
    )
    p1_lad = a3["p1_ladder"]
    print(
        f"3x+1 Record Ladder (x0 < {p1_lad['max_x']}): best_bd={p1_lad['best_bd']} | champs={p1_lad['champions']}"
    )
    print(
        _format_table(
            ["RecL", "mu+1", "rate+1", "wu10lg/L", "mu-1", "mu+5", "mu+13", "mu5x+1"],
            [
                [
                    fr["l_val"],
                    fr["mu_c"] if fr["mu_c"] is not None else "None",
                    f"{fr['rate']:.5f}" if fr["rate"] is not None else "-",
                    f"{fr['wu_poly_rate']:.5f}",
                    a3["cmp_ladders"][0]["floors"][fr["l_val"]]
                    if a3["cmp_ladders"][0]["floors"][fr["l_val"]] is not None
                    else "None",
                    a3["cmp_ladders"][1]["floors"][fr["l_val"]]
                    if a3["cmp_ladders"][1]["floors"][fr["l_val"]] is not None
                    else "None",
                    a3["cmp_ladders"][2]["floors"][fr["l_val"]]
                    if a3["cmp_ladders"][2]["floors"][fr["l_val"]] is not None
                    else "None",
                    a3["cmp_ladders"][3]["floors"][fr["l_val"]]
                    if a3["cmp_ladders"][3]["floors"][fr["l_val"]] is not None
                    else "None",
                ]
                for fr in p1_lad["floor_rows"]
            ],
        )
    )
    print(
        f"Foil26[record_floor]: std={a4['rf_std_verdict']}(killed={a4['rf_std_killed']}/26) "
        f"shell={a4['rf_shell_killed']}/26 | killed={list(a4['rf_shell_killed_by'])}"
    )
    print(
        f"Foil26[acyclic_pos_record]: std={a4['ap_std_verdict']}(killed={a4['ap_std_killed']}/26) "
        f"shell={a4['ap_shell_killed']}/26 | synth_foil3={a4['synth_foil3_count']} "
        f"(viols={a4['synth_foil3_viols']}) | horizon_tautology={a4['horizon_tautology']}"
    )
    print(
        f"Subcrit B={a4['subcrit_b']} {list(a4['subcrit_mults'])}B: "
        f"3x+1={list(a4['np_3p1_ap'])} | 3x+5={list(a4['np_3p5'])} | "
        f"3x+13={list(a4['np_3p13'])} | false_pos={a4['subcrit_false_pos']}"
    )


def _print_lab_wu_horizon_record(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Wu-Horizon Super-Polynomial Record-Floor Sprint "
        f"(exact_viols={metrics['exact_viols']}: "
        f"a1={a1['pos_cycle_subcrit_viols']}/{a1['pos_cycle_bound_viols']}/"
        f"{a1['record_mono_viols']}/{a1['dict_mu_viols']}/{a1['foil1d_viols']}, "
        f"a2={a2['rec_viols']}/{a2['lte_viols']}/{a2['s_unit_id_viols']}/"
        f"{a2['drift_id_viols']}/{a2['v2_jump_viols']}, "
        f"a3={a3['theta_viols']}/{a3['resultant_viols']}/{a3['lll_eval_viols']}, "
        f"a4={a4['foil_exact_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']}"
    )
    print(
        f"Foil 1c positive-c exit audit: unextinguished={a1['pos_c_unextinguished']} | "
        f"max_exit_depth={a1['max_pos_c_exit_depth']} | all_lt_600={a1['all_pos_c_lt_600']}"
    )
    print(
        _format_table(
            ["Foil1c", "map", "x0", "exit", "t0", "S", "m", "bound"],
            [
                [
                    r["name"],
                    r["map"],
                    r["x0"],
                    r["exit_depth"],
                    r["t0"] if r["t0"] is not None else "-",
                    r["period_s"] if r["period_s"] is not None else "-",
                    r["m_cyc"] if r["m_cyc"] is not None else "-",
                    r["upper_bound"] if r["upper_bound"] is not None else "-",
                ]
                for r in a1["pos_c_rows"]
            ],
        )
    )
    p1_lad = a1["p1_ladder"]
    cmp_map = {str(lad["system"]): lad for lad in a1["cmp_ladders"]}
    print(
        f"3x+1 Record Ladder (x0 < {p1_lad['max_x']}): best_bd={p1_lad['best_bd']} | "
        f"champs={list(p1_lad['champions'][-8:])}"
    )
    print(
        _format_table(
            ["RecL", "mu+1", "rate+1", "wu10lg/L", "mu+5", "mu+13", "mu-1", "mu5x+1"],
            [
                [
                    fr["l_val"],
                    fr["mu_c"] if fr["mu_c"] is not None else "None",
                    f"{fr['rate']:.5f}" if fr["rate"] is not None else "-",
                    f"{fr['wu_poly_rate']:.5f}",
                    cmp_map["3x+5"]["floors"][fr["l_val"]] if cmp_map["3x+5"]["floors"][fr["l_val"]] is not None else "None",
                    cmp_map["3x+13"]["floors"][fr["l_val"]] if cmp_map["3x+13"]["floors"][fr["l_val"]] is not None else "None",
                    cmp_map["3x-1"]["floors"][fr["l_val"]] if cmp_map["3x-1"]["floors"][fr["l_val"]] is not None else "None",
                    cmp_map["5x+1"]["floors"][fr["l_val"]] if cmp_map["5x+1"]["floors"][fr["l_val"]] is not None else "None",
                ]
                for fr in p1_lad["floor_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["DictL", "|C_L|", "mu+1", "mu+5", "mu+13", "mu-1", "gap0+", "gap0-", "asym"],
            [
                [
                    r["l_val"],
                    r["n_words"],
                    r["mu_by_c"][1],
                    r["mu_by_c"][5],
                    r["mu_by_c"][13],
                    r["mu_by_c"][-1],
                    r["pos_gaps_8"][0],
                    r["neg_gaps_8"][0],
                    f"{r['gap_asym_ratio']:.3f}",
                ]
                for r in a1["dict_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["RunPair", "L/B", "k", "k/L", "H/L", "uM", "rM", "qMin", "mLogq/A", "bkMed", "bkMax", "terms"],
            [
                [
                    r["label"],
                    f"{r['l_over_b']:.1f}",
                    r["k_zeros"],
                    f"{r['k_over_l']:.3f}",
                    f"{r['h_over_l']:.3f}",
                    r["u_max"],
                    r["r_max"],
                    str(r["q_min"])[:10],
                    f"{r['mean_logq_a']:.3f}",
                    f"{r['baker_med']:.3f}",
                    f"{r['baker_max']:.3f}",
                    r["n_s_unit_terms"],
                ]
                for r in a2["orbit_rows"]
            ],
        )
    )
    print(
        f"Baker proxy: 3x+1 max={a2['p1_baker_max']:.4f} | mean_logq/A={a2['p1_mean_logq_a']:.4f} | "
        f"mean_k/L={a2['p1_mean_k_over_l']:.4f} | synth_small_q max={a2['synth_baker_max']:.4f}"
    )
    print(
        _format_table(
            ["SubspCZ", "L/B", "nVal", "thMax", "thEnd", "abcMax", "hRat", "lllD3", "lllD4", "gcdMn", "gcdMx"],
            [
                [
                    r["label"],
                    f"{r['l_over_b']:.1f}",
                    r["n_valleys"],
                    f"{r['theta_max']:.4f}",
                    f"{r['theta_end']:.4f}",
                    f"{r['abc_max']:.4f}" if r["abc_max"] is not None else "-",
                    f"{r['h_rat_max']:.2f}",
                    f"{r['lll_d3_rat']:.3f}",
                    f"{r['lll_d4_rat']:.3f}",
                    f"{r['gcd_mean']:.3f}",
                    f"{r['gcd_max']:.3f}",
                ]
                for r in a3["orbit_rows"]
            ],
        )
    )
    print(
        f"Dual FoilGate ({a4['gate26_count']} mod3_26 + {a4['gate_wu_count']} wu_horizon):"
    )
    print(
        _format_table(
            ["Mode", "mod3_26", "k26", "wu600", "kWu", "champFP", "taut?", "k26_by"],
            [
                [
                    m_name,
                    rep["mod3_26_verdict"],
                    rep["mod3_26_killed"],
                    rep["wu_verdict"],
                    rep["wu_killed"],
                    rep["champion_fp_count"],
                    rep["horizon_tautology"],
                    ",".join(rep["mod3_26_killed_by"]) if rep["mod3_26_killed_by"] else "-",
                ]
                for m_name, rep in a4["mode_reports"].items()
            ],
        )
    )


def _print_lab_real_mellin_krasikov(res: Dict[str, object]) -> None:
    metrics = res["metrics"]
    a1 = metrics["audit1"]
    a2 = metrics["audit2"]
    a3 = metrics["audit3"]
    a4 = metrics["audit4"]
    print(
        f"=== Wall 1 Lab Real-Mellin Krasikov-Lagarias Dual, Zero-Wrap Tree, & Backward-IFS Sprint "
        f"(exact_viols={metrics['exact_viols']}: "
        f"a1={a1['prepend_viols']}/{a1['dict_viols']}/{a1['markov_viols']}/{a1['unif_viols']}/{a1['karp_viols']}, "
        f"a2={a2['zero_wrap_viols']}/{a2['arch_ballot_viols']}/{a2['poly_exit_viols']}, "
        f"a3={a3['ifs_id_viols']}/{a3['pole_sign_viols']}/{a3['ent_viols']}, "
        f"a4={a4['foil_exact_viols']}) ==="
    )
    print(
        f"Verdict: {res['verdict']} | Mode: {res['evidence_mode']} | Foil2 separated: {metrics['foil2_separated']} | "
        f"alpha*={a1['alpha_star']:.6f} | f(alpha*)={a1['f_alpha_star']:.6f} | pi2_crit={a1['pi2_crit_share']:.5f}"
    )
    print(
        _format_table(
            ["MellinL", "|C_L|", "rho_L", "mu+1", "M+1", "L_lap", "zetaR", "M-1", "M+5", "M+13", "F1d_w", "M_5x1"],
            [
                [
                    r["l_val"],
                    r["n_words"],
                    f"{r['rho_l']:.5f}",
                    r["mu_p1"],
                    f"{r['m_p1']:.5f}",
                    f"{r['l_p1']:.2f}",
                    f"{r['zeta_rat']:.3f}",
                    f"{r['m_m1']:.4f}",
                    f"{r['m_p5']:.4f}",
                    f"{r['m_p13']:.4f}",
                    f"{r['f1d_w']:.2e}",
                    f"{r['m_f5']:.4f}" if r["m_f5"] is not None else "-",
                ]
                for r in a1["level_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["StratL", "K", "3^K", "pi2(+1)", "neg1(+1)", "pos1(-1)", "liftMax"],
            [
                [
                    r["l_val"],
                    r["k_mod3"],
                    r["mod_n"],
                    f"{r['pi2_p1']:.5f}",
                    f"{r['neg1_p1']:.5f}",
                    f"{r['pos1_m1']:.5f}",
                    f"{r['lift_max']:.5f}",
                ]
                for r in a1["emp_strat_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["KarpK", "3^K", "rhoUnif", "full", "no_-1(S,m,r)", "no_int(S,m,r)", "no_rat(S,m,r)"],
            [
                [
                    r["k_mod3"],
                    r["mod_n"],
                    f"{r['rho_unif']:.5f}",
                    f"{r['full']['rho_adv']:.5f}",
                    f"{r['no_neg1']['rho_adv']:.5f}({r['no_neg1']['cycle_s']},{r['no_neg1']['cycle_m']},{r['no_neg1']['cycle_seed']})",
                    f"{r['no_int_cycles']['rho_adv']:.5f}({r['no_int_cycles']['cycle_s']},{r['no_int_cycles']['cycle_m']},{r['no_int_cycles']['cycle_seed']})",
                    f"{r['no_small_rat']['rho_adv']:.5f}({r['no_small_rat']['cycle_s']},{r['no_small_rat']['cycle_m']},{r['no_small_rat']['cycle_seed']})",
                ]
                for r in a1["karp_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["ZeroWrap", "L", "B", "sNW", "sNW/L", "bd/L", "nArch", "maxA/L", "injRate", "m/L"],
            [
                [
                    r["label"],
                    r["l_val"],
                    r["b_bits"],
                    r["s_nowrap"],
                    f"{r['s_nowrap_rat']:.4f}",
                    f"{r['uncond_bd']:.4f}",
                    r["n_arches"],
                    f"{r['max_arch_rat']:.4f}",
                    f"{r['inj_rate']:.5f}",
                    f"{r['m_over_l']:.5f}",
                ]
                for r in a2["orbit_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["Foil1cPoly", "exit", "t0", "S", "m_cyc", "polyBd", "expLog10"],
            [
                [
                    r["label"],
                    r["exit_depth"],
                    r["t0"],
                    r["period_s"],
                    r["m_cyc"],
                    r["poly_bd"],
                    f"{r['exp_log10']:.2f}",
                ]
                for r in a2["foil1c_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["IFS_L", "|C_L|", "min|p*|", "max|p*|", "minGap+1", "minGap-1", "mu+1"],
            [
                [
                    r["l_val"],
                    r["n_words"],
                    f"{r['min_abs_p']:.5f}",
                    f"{r['max_abs_p']:.2f}",
                    f"{r['min_gap_p1']:.4f}",
                    f"{r['min_gap_m1']:.5f}",
                    r["mu_p1"],
                ]
                for r in a3["ifs_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["JointEnt", "L", "MI(4,9)", "KL(4,9)", "H(4,9)", "MI(8,9)", "KL(8,9)", "H(8,9)"],
            [
                [
                    r["label"],
                    r["l_val"],
                    f"{r['mi_4_9']:.5f}",
                    f"{r['kl_4_9']:.4f}",
                    f"{r['h_4_9']:.4f}",
                    f"{r['mi_8_9']:.5f}",
                    f"{r['kl_8_9']:.4f}",
                    f"{r['h_8_9']:.4f}",
                ]
                for r in a3["ent_rows"]
            ],
        )
    )
    print(
        _format_table(
            ["Mode", "mod3_26", "k26", "wu600", "kWu", "champFP", "taut?", "k26_by"],
            [
                [
                    m_name,
                    rep["mod3_26_verdict"],
                    rep["mod3_26_killed"],
                    rep["wu_verdict"],
                    rep["wu_killed"],
                    rep["champion_fp_count"],
                    rep["horizon_tautology"],
                    ",".join(rep["mod3_26_killed_by"]) if rep["mod3_26_killed_by"] else "-",
                ]
                for m_name, rep in a4["mode_reports"].items()
            ],
        )
    )


_SPRINT_E_REGISTRY = CliCommandRegistry(
    specs=(
        ProbeSubcommandSpec(
            name="cascade-bhargava-supercrit",
            help_text="Run DE-0246 m-stratified cascade, Bhargava-Coppersmith LLL, and super-critical record sprint",
            args=(
                ArgSpec(("--max-bits",), {"type": int, "default": 16, "help": "Max dyadic shell B for Audit 1 cascade (default 16)"}),
                ArgSpec(("--max-bhargava-l",), {"type": int, "default": 14, "help": "Max horizon L for Audit 2 Bhargava LLL (default 14)"}),
                ArgSpec(("--max-exact-l",), {"type": int, "default": 21, "help": "Max exact tree horizon L for Audit 3 (default 21)"}),
                ArgSpec(("--max-record-bits",), {"type": int, "default": 17, "help": "Max bit-width for Audit 3 3x+1 record scan (default 17)"}),
                ArgSpec(("--max-foil-bits",), {"type": int, "default": 12, "help": "Max shell B for Audits 2B/4 (default 12)"}),
                ArgSpec(("--seed",), {"type": int, "default": 42, "help": "Seed recorded in ProbeResult (default 42)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            config_factory=lambda ns: CascadeBhargavaSupercritConfig(
                max_bits=ns.max_bits,
                max_bhargava_l=ns.max_bhargava_l,
                max_exact_l=ns.max_exact_l,
                max_record_bits=ns.max_record_bits,
                max_foil_bits=ns.max_foil_bits,
                seed=ns.seed,
            ),
            probe_cls=CascadeBhargavaSupercritProbe,
            printer=_print_lab_cascade_bhargava_supercrit,
        ).to_subcommand(),
        ProbeSubcommandSpec(
            name="wu-horizon-record",
            help_text="Run DE-0247 Attack 1 Wu-horizon super-polynomial record-floor sprint",
            args=(
                ArgSpec(("--max-foil-horizon",), {"type": int, "default": 2000, "help": "Max horizon for Foil 1c positive-c exit audit (default 2000)"}),
                ArgSpec(("--max-exact-l",), {"type": int, "default": 20, "help": "Max exact tree horizon for 3x+c dictionary (default 20)"}),
                ArgSpec(("--max-record-bits",), {"type": int, "default": 17, "help": "Max bit-width for 3x+1 record scan (default 17)"}),
                ArgSpec(("--cmp-record-bits",), {"type": int, "default": 15, "help": "Max bit-width for comparison maps (default 15)"}),
                ArgSpec(("--record-l-cap",), {"type": int, "default": 600, "help": "Horizon cap for record ladder and wu_horizon gate (default 600)"}),
                ArgSpec(("--seed",), {"type": int, "default": 42, "help": "Seed recorded in ProbeResult (default 42)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            config_factory=lambda ns: WuHorizonRecordConfig(
                max_foil_horizon=ns.max_foil_horizon,
                max_exact_l=ns.max_exact_l,
                max_record_bits=ns.max_record_bits,
                cmp_record_bits=ns.cmp_record_bits,
                record_l_cap=ns.record_l_cap,
                seed=ns.seed,
            ),
            probe_cls=WuHorizonRecordProbe,
            printer=_print_lab_wu_horizon_record,
        ).to_subcommand(),
        ProbeSubcommandSpec(
            name="real-mellin-krasikov",
            help_text="Run DE-0248 real-Mellin Krasikov-Lagarias dual, zero-wrap tree, and backward-IFS sprint",
            args=(
                ArgSpec(("--max-exact-l",), {"type": int, "default": 20, "help": "Max exact tree horizon L for Audit 1 (default 20)"}),
                ArgSpec(("--max-k-mod3",), {"type": int, "default": 5, "help": "Max K for mod-3^K Karp LP dual audit (default 5)"}),
                ArgSpec(("--max-emp-k",), {"type": int, "default": 4, "help": "Max K for empirical mod-3^K lifting audit (default 4)"}),
                ArgSpec(("--max-record-bits",), {"type": int, "default": 17, "help": "Max bit-width for 3x+1 champion scan (default 17)"}),
                ArgSpec(("--cmp-record-bits",), {"type": int, "default": 15, "help": "Max bit-width for comparison maps (default 15)"}),
                ArgSpec(("--record-l-cap",), {"type": int, "default": 600, "help": "Horizon cap for record scan and wu_horizon gate (default 600)"}),
                ArgSpec(("--seed",), {"type": int, "default": 42, "help": "Seed recorded in ProbeResult (default 42)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            config_factory=lambda ns: RealMellinKrasikovConfig(
                max_exact_l=ns.max_exact_l,
                max_k_mod3=ns.max_k_mod3,
                max_emp_k=ns.max_emp_k,
                max_record_bits=ns.max_record_bits,
                cmp_record_bits=ns.cmp_record_bits,
                record_l_cap=ns.record_l_cap,
                seed=ns.seed,
            ),
            probe_cls=RealMellinKrasikovProbe,
            printer=_print_lab_real_mellin_krasikov,
        ).to_subcommand(),
    ),
    dest_attr="lab_command",
)


def register_lab_sprint_e_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register post-L2 zero-Lean sprint batch E subcommands (DE-0246+) via `CliCommandRegistry`."""
    _SPRINT_E_REGISTRY.register_all(lab_sub)


def dispatch_lab_sprint_e_command(args: argparse.Namespace) -> bool:
    """Execute sprint batch E command in `O(1)` via `CliCommandRegistry`."""
    return _SPRINT_E_REGISTRY.dispatch(args)


# APAF Bioinformatics | cli_lab_sprints_e.py | Approved | 2026-12-19
