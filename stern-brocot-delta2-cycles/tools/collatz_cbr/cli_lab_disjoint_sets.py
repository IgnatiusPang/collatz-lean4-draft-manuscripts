"""Declarative loop-free CLI registration for Disjoint-Set, Hypercube, and Cordoba-Kakeya Lab."""

from __future__ import annotations

import argparse
from typing import Dict

from .cli_framework import ArgSpec, AsciiTable, CliCommandRegistry, CliOutputEmitter, SubcommandSpec
from .wall1_lab import (
    BellmanSpectralConfig,
    BellmanSpectralEngine,
    BoundaryAntichainBuilder,
    CordobaKakeyaTubeAnalyzer,
    CrossPrimePeriodicKirchhoffEngine,
    DisjointBranchSetSampler,
    DisjointSetConfig,
    DisjointSetViewAnalyzer,
    DualWeightedTruncationAuditEngine,
    FeketeJensenEscapeEngine,
    GeneralPeriodBlockEngine,
    HypercubePartitionAnalyzer,
    KrasikovLagariasAsymptoticLpEngine,
    KrasikovMdpPolicyEngine,
    MacroChainResolventEngine,
    MinEnvelopePerronEngine,
    PillaiFinitenessAndSuperBlockEngine,
    ProfiniteThreadConfig,
    ProfiniteThreadMicroscopeEngine,
    ProjectiveDigitErasureAndCoveringEngine,
    Stage1VbarProbeEngine,
    StarvationDynamicsEngine,
    SyracuseStepAlgebraEngine,
    TelescopingSyracuseMinHEngine,
    TruncatedSubshiftKirchhoffOracleEngine,
    TwoMapCollatzIFSAnalyzer,
    TwoMapIFSConfig,
    random_matched_hypercube_partition,
)

_EMITTER = CliOutputEmitter()
_TABLE = AsciiTable()


def _print_branch_sample(payload: Dict[str, object]) -> None:
    dchk = payload["disjoint_check"]
    print(
        f"Disjoint Branch Sample ({payload['a_mult']}x+{payload['c_offset']}, B={payload['bits']}) "
        f"| disjoint={dchk['pairwise_disjoint']} | chain({payload['sample_chain_root']})={payload['sample_chain_size']}"
    )
    fit = payload.get("density_fit") or {}
    if isinstance(fit, dict) and fit.get("rows"):
        print(f"Kirchhoff fit: mean_kappa={fit['mean_kappa']:.6f}, max_rel_err={fit['max_rel_err']:.6f}")
        print(
            _TABLE.format_dicts(
                ("seed", "mod_3r", "count", "h_r", "kappa_est"),
                ("seed", "mod_3r", "count", "h_r", "kappa_est"),
                fit["rows"],  # type: ignore[arg-type]
            )
        )


def _print_starvation_dynamics(payload: Dict[str, object]) -> None:
    ora = payload["exact_oracle_641"]
    print(
        f"Starvation Dynamics (#641): verdict={payload['verdict']} "
        f"| exact_ok={ora['all_exact_ok']} | mart_ok={ora['martingale_all_ok']} "
        f"| sib_ok={ora['sibling_all_ok']} | collatz_closed={payload['collatz_conjecture_closed']}"
    )
    if payload.get("numpy_available"):
        mono = payload["alpha_monotonicity"]
        cap = payload["capped_escape_sweep"]
        print(
            f"alpha_monotone={mono['all_monotone_decreasing']} "
            f"| clears_084={cap['clears_084_record']} (1/lam(0.84)={cap['inv_lam_084']})"
        )


def _print_profinite_thread(payload: Dict[str, object]) -> None:
    ora = payload["exact_oracle_645"]
    print(
        f"Profinite Thread Microscope (#645): verdict={payload['verdict']} "
        f"| farkas_ok={ora['all_farkas_ok']} | p7_dead={ora['p7_dead_ok']} "
        f"| holder_ok={ora['all_holder_ok']} | collatz_closed={payload['collatz_conjecture_closed']}"
    )
    if payload.get("numpy_available"):
        print(
            _TABLE.format_dicts(
                ("level_b", "rho_nl_lower", "b_times_gap", "shannon_rate_top", "renyi2_dim_top", "greedy_agreement", "rho_greedy_lower", "konig_survivor_mass"),
                ("B", "rho_NL", "B*gap", "H_rate", "D2", "agree", "rho_greed", "konig_m"),
                payload["sweep_s1"],  # type: ignore[arg-type]
            )
        )


def _print_two_map_ifs(payload: Dict[str, object]) -> None:
    ora = payload["exact_oracle_647"]
    print(
        f"Two-Map Collatz IFS Microscope (#647): verdict={payload['verdict']} "
        f"| bij_ok={ora['all_bijection_ok']} | word_ok={ora['all_word_ok']} "
        f"| prime_iff_ok={ora['all_prime_iff_ok']} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    if payload.get("numpy_available"):
        print("p = 3 vs p = 5 at s = 1.0:")
        print(
            _TABLE.format_dicts(
                ("prime_p", "level_b", "rho_nl", "b_times_gap"),
                ("p", "B", "rho_NL", "B*gap"),
                payload["p3_vs_p5_s1"]["p3_s1_rows"] + payload["p3_vs_p5_s1"]["p5_s1_rows"],  # type: ignore[operator]
            )
        )


def _handle_two_map_ifs(args: argparse.Namespace) -> None:
    payload = TwoMapCollatzIFSAnalyzer().run_full_audit(
        TwoMapIFSConfig(
            max_word_n=int(args.max_n),
            bellman_p3_max_b=int(args.p3_max_b),
            bellman_p5_max_b=int(args.p5_max_b),
            bellman_iters=int(args.iters),
            char_p3_b=int(args.char_p3_b),
            char_p5_b=int(args.char_p5_b),
        )
    )
    _EMITTER.emit(payload, bool(args.json), _print_two_map_ifs)


def _handle_profinite_thread(args: argparse.Namespace) -> None:
    payload = ProfiniteThreadMicroscopeEngine().run_full_audit(
        ProfiniteThreadConfig(
            max_level_b=int(args.max_b),
            power_iters=int(args.iters),
            primal_iters=int(args.primal_iters),
        )
    )
    _EMITTER.emit(payload, bool(args.json), _print_profinite_thread)


def _handle_starvation_dynamics(args: argparse.Namespace) -> None:
    payload = StarvationDynamicsEngine().run_full_audit(
        max_m=int(args.max_m),
        max_b=int(args.max_b),
    )
    _EMITTER.emit(payload, bool(args.json), _print_starvation_dynamics)


def _handle_branch_sample(args: argparse.Namespace) -> None:
    payload = DisjointSetViewAnalyzer().summarize_branch_sample(
        a_mult=int(args.a_mult),
        c_offset=int(args.c_offset),
        bits=int(args.bits),
        max_root=int(args.root),
    )
    _EMITTER.emit(payload, bool(args.json), _print_branch_sample)


def _print_kirchhoff(payload: Dict[str, object]) -> None:
    print(
        f"Kirchhoff Symbolic Suite (max_level={payload['max_level']}) "
        f"| nilpotency_ok={payload['all_nilpotency_ok']} | lean389_parity_ok={payload['all_lean389_parity_ok']}"
    )
    print(
        _TABLE.format_dicts(
            ("r_level", "n_states", "min_h", "max_h", "spread_ratio", "satisfies_de0136"),
            ("r_level", "n_states", "min_h", "max_h", "spread_ratio", "satisfies_de0136"),
            payload["de0136_singularity"],  # type: ignore[arg-type]
        )
    )


def _handle_kirchhoff(args: argparse.Namespace) -> None:
    payload = DisjointSetViewAnalyzer().run_kirchhoff_suite(max_level=int(args.max_level))
    _EMITTER.emit(payload, bool(args.json), _print_kirchhoff)


def _print_hypercube_kakeya(payload: Dict[str, object]) -> None:
    print(
        f"Hypercube & Cordoba-Kakeya (B={payload['bits']}) "
        f"| max_plancherel_defect={payload['hypercube']['max_plancherel_defect']:.3e} "
        f"| cut/rnd={payload['hypercube']['cut_over_random']:.4f} "
        f"| cordoba={payload['cordoba']['cordoba_lhs_over_rhs']:.4f}"
    )


def _handle_hypercube_kakeya(args: argparse.Namespace) -> None:
    bits = int(args.bits)
    a_mult = int(args.a_mult)
    c_offset = int(args.c_offset)
    sampler = DisjointBranchSetSampler(a_mult=a_mult, c_offset=c_offset)
    builder = BoundaryAntichainBuilder(a_mult=a_mult, c_offset=c_offset)
    hyp = HypercubePartitionAnalyzer()
    kak = CordobaKakeyaTubeAnalyzer()
    roots = builder.four_pow_live_roots(6) if (a_mult, c_offset) == (3, 1) else builder.cycle_basin_roots()
    part = sampler.partition_odd_cube_fast(bits=bits, target_roots=roots, max_steps=400)
    selected = dict(filter(lambda kv: kv[0] in roots and len(kv[1]) > 0, part.items()))
    hyp_sum = hyp.partition_cut_and_walsh_summary(selected, bits=bits)
    sizes = tuple(map(len, selected.values()))
    rand_map = random_matched_hypercube_partition(sizes, bits=bits, seed=int(args.seed))
    mod2_b = min(int(args.mod2_bits), max(2, bits - 2))
    mod3_r = int(args.mod3_exp)
    cb_real = kak.cordoba_l2_bush_ratio(tuple(selected.values()), mod2_b, mod3_r)
    cb_rand = kak.cordoba_l2_bush_ratio(tuple(rand_map.values()), mod2_b, mod3_r)
    payload: Dict[str, object] = {
        "a_mult": a_mult,
        "c_offset": c_offset,
        "bits": bits,
        "roots": list(roots),
        "hypercube": hyp_sum,
        "cordoba": cb_real,
        "cordoba_random": cb_rand,
        "shadow_overlap": kak.shadow_overlap_matrix(selected, mod2_b, mod3_r),
    }
    _EMITTER.emit(payload, bool(args.json), _print_hypercube_kakeya)


def _print_audit(payload: Dict[str, object]) -> None:
    print(
        f"Disjoint-Set 5-Foil Audit: verdict={payload['verdict']} "
        f"| kirchhoff_ok={payload['stage1_kirchhoff_ok']} "
        f"| stage3_sep={payload['stage3_separates_pos_from_foils']} "
        f"| max_defect={payload['max_plancherel_defect']:.3e} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    print(
        _TABLE.format_dicts(
            ("label", "bits", "cut_over_random_analytic", "cordoba_over_random", "stage1_late_tv", "stage1_late_frac_7_mod9"),
            ("label", "bits", "cut_over_random_analytic", "cordoba_over_random", "stage1_late_tv", "stage1_late_frac_7_mod9"),
            payload["foil_rows_at_max_b"],  # type: ignore[arg-type]
        )
    )


def _handle_audit(args: argparse.Namespace) -> None:
    bits_list = tuple(AsciiTable.parse_int_csv(str(args.bits)))
    cfg = DisjointSetConfig(
        bits_list=bits_list,
        max_kirchhoff_level=int(args.max_level),
        shadow_mod2_bits=int(args.mod2_bits),
        shadow_mod3_exp=int(args.mod3_exp),
        max_generations=int(args.max_generations),
        seed=int(args.seed),
    )
    report = DisjointSetViewAnalyzer().run_audit(cfg)
    _EMITTER.emit(report.payload, bool(args.json), _print_audit)


def _print_stage1_vbar(payload: Dict[str, object]) -> None:
    print(
        f"Stage 1 vBar / TopShellMaxEnv Probe: verdict={payload['verdict']} "
        f"| parity_ok={payload['solver_parity']['parity_ok']} "
        f"| min_log_floor={payload['b1_vbar_and_neg_moments']['min_de0142_log_floor']:.4f} "
        f"| neg_submart={payload['b1_vbar_and_neg_moments']['all_neg_moments_submartingale']} "
        f"| wiener_growth={payload['b2_top_shell_and_fourier']['wiener_l1_growth_ratio']:.3f} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    print(
        _TABLE.format_dicts(
            ("k_level", "mod_3k", "dc_mean", "wiener_l1", "max_ac_coeff", "wiener_over_dc"),
            ("k_level", "mod_3k", "dc_mean", "wiener_l1", "max_ac_coeff", "wiener_over_dc"),
            payload["b2_top_shell_and_fourier"]["dft_rows"],  # type: ignore[arg-type]
        )
    )


def _handle_stage1_vbar(args: argparse.Namespace) -> None:
    bits_list = tuple(AsciiTable.parse_int_csv(str(args.bits)))
    payload = Stage1VbarProbeEngine(c_offset=1).run_full_probe(
        max_k=int(args.max_k),
        bits_list=bits_list,
        fourier_max_k=int(args.fourier_max_k),
        max_generations=int(args.max_generations),
    )
    _EMITTER.emit(payload, bool(args.json), _print_stage1_vbar)


def _print_min_envelope(payload: Dict[str, object]) -> None:
    fit = payload["gap_power_law_fit"]
    print(
        f"Min-Envelope Perron Probe: verdict={payload['verdict']} "
        f"| implied_gamma={fit['implied_gamma']:.4f} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    print(
        _TABLE.format_dicts(
            ("m_depth", "mod_3m", "n_states", "rho_min", "gap_1_minus_rho", "m_times_gap"),
            ("m_depth", "mod_3m", "n_states", "rho_min", "gap_1_minus_rho", "m_times_gap"),
            payload["perron_rows"],  # type: ignore[arg-type]
        )
    )


def _handle_min_envelope(args: argparse.Namespace) -> None:
    payload = MinEnvelopePerronEngine().run_full_probe(
        max_m=int(args.max_m),
        max_r=int(args.max_r),
    )
    _EMITTER.emit(payload, bool(args.json), _print_min_envelope)


def _print_truncation_subshift(payload: Dict[str, object]) -> None:
    s1 = payload["summary_3x1_s1"]
    sub = payload["lean626_subshift_oracle"]
    print(
        f"W3-B Truncation & #626 Subshift Audit: verdict={payload['verdict']} "
        f"| top_h_mean=[{s1['min_top_h_mean']:.4f}, {s1['max_top_h_mean']:.4f}] "
        f"| max_corner={s1['max_corner_spike_h']:.4f} "
        f"| exact_s1_ok={sub['exact_s1_all_ok']} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    print(
        _TABLE.format_dicts(
            ("r_level", "mod_3r", "corner_s050", "corner_s_sing", "corner_s084", "corner_s100"),
            ("r_level", "mod_3r", "corner_s050", "corner_s_sing", "corner_s084", "corner_s100"),
            payload["corner_spike_rows"],  # type: ignore[arg-type]
        )
    )


def _handle_truncation_subshift(args: argparse.Namespace) -> None:
    bits_list = tuple(map(int, filter(None, str(args.bits).split(","))))
    payload = DualWeightedTruncationAuditEngine().run_full_audit(
        bits_list=bits_list,
        max_r=int(args.max_r),
    )
    _EMITTER.emit(payload, bool(args.json), _print_truncation_subshift)


def _print_macro_chain_audit(payload: Dict[str, object]) -> None:
    res = payload["resolvent_oracle"]
    env = payload["nonlinear_macro_min_envelope"]
    chn = payload["first_to_last_chain_partition"]
    print(
        f"Macro-Chain Resolvent Audit (#629 / DE-0339): verdict={payload['verdict']} "
        f"| exact_ok={res['all_exact_ok']} | float_ok={res['all_float_ok']} "
        f"| de0339_worse={env['all_macro_strictly_worse']} "
        f"| endpoints_ok={chn['all_endpoints_ok']} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    print(
        _TABLE.format_dicts(
            ("m_depth", "mod_3m", "rho_std", "rho_macro_r_min", "gap_std", "gap_macro", "gap_amp_ratio"),
            ("m_depth", "mod_3m", "rho_std", "rho_macro_r_min", "gap_std", "gap_macro", "gap_amp_ratio"),
            env["rows"],  # type: ignore[arg-type]
        )
    )


def _handle_macro_chain_audit(args: argparse.Namespace) -> None:
    bits_list = tuple(AsciiTable.parse_int_csv(str(args.bits)))
    payload = MacroChainResolventEngine().run_full_audit(
        bits_list=bits_list,
        max_m=int(args.max_m),
    )
    _EMITTER.emit(payload, bool(args.json), _print_macro_chain_audit)


def _print_step_algebra_audit(payload: Dict[str, object]) -> None:
    alg = payload["step_algebra_oracle"]
    bell = payload["threshold_bellman_amplification"]
    alt = payload["alt_centre_switching"]
    print(
        f"Syracuse Step Algebra Audit (#630 / DE-0340): verdict={payload['verdict']} "
        f"| alg_ok={alg['all_algebra_ok']} | res_ok={alg['all_subshift_resolvent_ok']} "
        f"| bellman_all_below_std={bell['all_strictly_below_std']} "
        f"| monotone_from_m3={bell['monotone_in_A_from_m3']} "
        f"| switch_spread={alt['top_b_mean_switches_spread']:.4f} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )


def _handle_step_algebra_audit(args: argparse.Namespace) -> None:
    bits_list = tuple(AsciiTable.parse_int_csv(str(args.bits)))
    payload = SyracuseStepAlgebraEngine().run_full_audit(
        bits_list=bits_list,
        max_m=int(args.max_m),
        max_a=int(args.max_a),
    )
    _EMITTER.emit(payload, bool(args.json), _print_step_algebra_audit)


def _print_cross_prime_audit(payload: Dict[str, object]) -> None:
    p1 = payload["periodic_multipliers"]
    p2 = payload["cross_prime_composite"]
    p3 = payload["pillai_and_multi_pair"]
    print(
        f"Cross-Prime Periodic & Pillai Audit (#631): verdict={payload['verdict']} "
        f"| periodic_ok={p1['all_ok']} | cross_prime_ok={p2['all_ok']} "
        f"| pillai_ok={p3['all_ok']} | collatz_closed={payload['collatz_conjecture_closed']}"
    )


def _handle_cross_prime_audit(args: argparse.Namespace) -> None:
    bits_list = tuple(AsciiTable.parse_int_csv(str(args.bits)))
    payload = CrossPrimePeriodicKirchhoffEngine().run_full_audit(bits_list=bits_list)
    _EMITTER.emit(payload, bool(args.json), _print_cross_prime_audit)


def _print_pillai_superblock_audit(payload: Dict[str, object]) -> None:
    p1 = payload["pillai_finiteness"]
    p2 = payload["superblock_regime_b_and_glide"]
    print(
        f"Pillai Finiteness & Super-Block Audit (#632): verdict={payload['verdict']} "
        f"| pillai_ok={p1['all_ok']} | c1_hits={0 if p1['c1_zero_hits'] else -1} "
        f"| c5_23={p1['c5_witness_23_found']} | cm1_5={p1['cm1_witness_5_found']} "
        f"| sb_family_ok={p2['family_all_ok']} | glide_viols={p2['glide_violations']} "
        f"| mean_sb_ratio={p2['typical_mean_superblock_over_L']:.4f} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )


def _handle_pillai_superblock_audit(args: argparse.Namespace) -> None:
    payload = PillaiFinitenessAndSuperBlockEngine().run_full_audit(
        max_lm=int(args.max_lm),
        max_m=int(args.max_m),
        glide_bits=int(args.glide_bits),
    )
    _EMITTER.emit(payload, bool(args.json), _print_pillai_superblock_audit)


def _print_krasikov_lp_limit(payload: Dict[str, object]) -> None:
    print(
        f"Krasikov-Lagarias Asymptotic LP Audit: verdict={payload['verdict']} "
        f"| max_k={payload.get('max_k')} | odd_c_ok={payload.get('odd_c_invariance_ok')} "
        f"| foil2_5x1_ok={payload.get('foil2_5x1_capped_ok')} "
        f"| log_gap_slope={payload.get('log_gap_vs_log_k_slope')} "
        f"| a1_k3_prim={payload.get('alpha1_k3_primal_feasible')}"
    )
    if payload.get("p3_rows"):
        print(
            _TABLE.format_dicts(
                ("level_k", "n_states", "alpha_lo", "alpha_hi", "k_times_gap", "support_frac", "dual_max_over_min"),
                ("level_k", "n_states", "alpha_lo", "alpha_hi", "k_times_gap", "support_frac", "dual_max_over_min"),
                payload["p3_rows"],  # type: ignore[arg-type]
            )
        )


def _handle_krasikov_lp_limit(args: argparse.Namespace) -> None:
    payload = KrasikovLagariasAsymptoticLpEngine().run_asymptotic_audit(max_k=int(args.max_k))
    _EMITTER.emit(payload, bool(args.json), _print_krasikov_lp_limit)


def _print_krasikov_mdp_policy(payload: Dict[str, object]) -> None:
    print(
        f"KL <-> T_min MDP Lift-Policy Audit: verdict={payload['verdict']} "
        f"| exact_ok={payload['exact_all_ok']} | perron_ok={payload.get('perron_parity_ok')}"
    )
    b2 = payload.get("b2_collapse_check") or {}
    if isinstance(b2, dict) and b2.get("has_scipy"):
        print(
            f"  DE-0345 b=2 collapse (k={b2['level_k']}): alpha_b1={b2['alpha_b1']} "
            f"vs alpha_b2={b2['alpha_b2']} (diff={b2['abs_diff']})"
        )
    if payload.get("p3_rows"):
        print(
            _TABLE.format_dicts(
                ("level_k", "n_prev", "alpha_kl", "alpha_policy_perron", "policy_gap", "top_digit_invariant_frac", "match_prev_level_frac"),
                ("level_k", "n_prev", "alpha_kl", "alpha_policy_perron", "policy_gap", "top_digit_invariant_frac", "match_prev_level_frac"),
                payload["p3_rows"],  # type: ignore[arg-type]
            )
        )


def _handle_krasikov_mdp_policy(args: argparse.Namespace) -> None:
    payload = KrasikovMdpPolicyEngine().run_mdp_policy_audit(max_k=int(args.max_k))
    _EMITTER.emit(payload, bool(args.json), _print_krasikov_mdp_policy)


def _print_telescoping_min_h(payload: Dict[str, object]) -> None:
    ex = payload["exact_checks"]
    exc = payload["spike_excision"]
    print(
        f"Telescoping T_lift & Syracuse min_h Audit | exact_ok={ex['all_exact_ok']} "  # type: ignore[index]
        f"| odd_c_ok={payload['odd_c_min_h_invariance_ok']} "
        f"| mono_ok={exc.get('all_mono_ok')} "  # type: ignore[union-attr]
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    pos = payload["pos_3x1_s1"]
    if isinstance(pos, dict) and pos.get("rows"):
        print(
            _TABLE.format_dicts(
                ("m", "n_states", "h_min", "h_max", "h_mean", "q01", "median", "step_ratio", "m_pow_067_min"),
                ("m", "n_states", "h_min", "h_max", "h_mean", "q01", "median", "step_ratio", "m_pow_067_min"),
                pos["rows"],  # type: ignore[arg-type]
            )
        )


def _print_fekete_jensen_escape(payload: Dict[str, object]) -> None:
    ora = payload["exact_oracle"]
    print(f"Fekete-Jensen Escape (#638) | has_numpy={payload['has_numpy']} | exact_all_ok={ora['all_exact_ok']}")


def _print_bellman_spectrum(payload: Dict[str, object]) -> None:
    if not bool(payload.get("has_numpy")):
        print(f"Bellman Spectral (#643) | has_numpy=False | odd_c_match={payload.get('odd_c_exact_match')}")
        return
    print(
        f"Bellman Spectral (#643) | p={payload['prime_p']} | max_B={payload['max_level_b']} "
        f"| telescoping_ok={payload['all_telescoping_ok']} | frac_b2_diff={payload['frac_b2_diff']:.3e} "
        f"| p7_b1={payload['p7_b1_rho']} | collatz_closed={payload['collatz_conjecture_closed']}"
    )


def _handle_bellman_spectrum(args: argparse.Namespace) -> None:
    cfg = BellmanSpectralConfig(max_level_b=int(args.max_b), power_iters=int(args.iters))
    payload = BellmanSpectralEngine(cfg).run_audit()
    _EMITTER.emit(payload, bool(args.json), _print_bellman_spectrum)


def _handle_fekete_jensen_escape(args: argparse.Namespace) -> None:
    payload = FeketeJensenEscapeEngine().run_audit(max_b=int(args.max_b), run_beam=not bool(args.no_beam))
    _EMITTER.emit(payload, bool(args.json), _print_fekete_jensen_escape)


def _handle_telescoping_min_h(args: argparse.Namespace) -> None:
    payload = TelescopingSyracuseMinHEngine().run_full_audit(max_m=int(args.max_m))
    _EMITTER.emit(payload, bool(args.json), _print_telescoping_min_h)


def _print_general_period_audit(payload: Dict[str, object]) -> None:
    p2 = payload["pillar2_const_val_all_v"]
    print(
        f"General Period Block & Wall-2 Audit (#633): verdict={payload['verdict']} "
        f"| p1_ok={payload['pillar1_ok']} | p1_cases={payload['pillar1_centre_cases']} "
        f"| p2_ok={p2['all_ok']} | p2_cases={p2['n_cases']} "
        f"| p3_ok={payload['pillar3_ok']} | collatz_closed={payload['collatz_conjecture_closed']}"
    )


def _handle_general_period_audit(args: argparse.Namespace) -> None:
    payload = GeneralPeriodBlockEngine().run_full_audit(
        max_lm=int(args.max_lm),
        max_v=int(args.max_v),
    )
    _EMITTER.emit(payload, bool(args.json), _print_general_period_audit)


def _print_projective_mahler_covering_audit(payload: Dict[str, object]) -> None:
    p1 = payload["pillar1_projective_algebra"]
    p2 = payload["pillar2_general_base_kirchhoff"]
    p3 = payload["pillar3_mahler_and_coverings"]
    print(
        f"Projective Algebra, Mahler-Cartier, & Covering Audit (#640): verdict={payload['verdict']} "
        f"| p1_ok={p1['all_ok']} | p2_ok={p2['all_ok']} | p3_ok={p3['all_ok']} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )


def _handle_projective_mahler_covering_audit(args: argparse.Namespace) -> None:
    payload = ProjectiveDigitErasureAndCoveringEngine().run_full_audit()
    _EMITTER.emit(payload, bool(args.json), _print_projective_mahler_covering_audit)


_REGISTRY = CliCommandRegistry(
    specs=(
        SubcommandSpec(
            name="disjoint-branch-sample",
            help_text="Sample disjoint backward branch sets, maximal unbranched chains, and Kirchhoff density fits",
            args=(
                ArgSpec(("--a-mult",), {"type": int, "default": 3}),
                ArgSpec(("--c-offset",), {"type": int, "default": 1}),
                ArgSpec(("--bits",), {"type": int, "default": 12}),
                ArgSpec(("--root",), {"type": int, "default": 11}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_branch_sample,
        ),
        SubcommandSpec(
            name="disjoint-kirchhoff-formula",
            help_text="Certify exact rational K_r nilpotency, #389 towerEigVec parity, and DE-0136 growth",
            args=(
                ArgSpec(("--max-level",), {"type": int, "default": 4}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_kirchhoff,
        ),
        SubcommandSpec(
            name="disjoint-hypercube-kakeya",
            help_text="Compute Q_{B-1} Walsh orthogonality, Hamming cut boundaries, and Cordoba-Kakeya tube overlaps",
            args=(
                ArgSpec(("--a-mult",), {"type": int, "default": 3}),
                ArgSpec(("--c-offset",), {"type": int, "default": 1}),
                ArgSpec(("--bits",), {"type": int, "default": 12}),
                ArgSpec(("--mod2-bits",), {"type": int, "default": 4}),
                ArgSpec(("--mod3-exp",), {"type": int, "default": 2}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_hypercube_kakeya,
        ),
        SubcommandSpec(
            name="disjoint-set-audit",
            help_text="Run full Stage 1 & Stage 3 5-Foil disjoint-set, hypercube, and Cordoba-Kakeya audit",
            args=(
                ArgSpec(("--bits",), {"type": str, "default": "10,12,14,16"}),
                ArgSpec(("--max-level",), {"type": int, "default": 4}),
                ArgSpec(("--mod2-bits",), {"type": int, "default": 4}),
                ArgSpec(("--mod3-exp",), {"type": int, "default": 2}),
                ArgSpec(("--max-generations",), {"type": int, "default": 18}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_audit,
        ),
        SubcommandSpec(
            name="disjoint-stage1-vbar-probe",
            help_text="Run Stage 1 vBar/DE-0142/negative-moment, TopShellMaxEnv mod-3^k DFT, and starvation-escape probe",
            args=(
                ArgSpec(("--max-k",), {"type": int, "default": 12}),
                ArgSpec(("--bits",), {"type": str, "default": "10,12,14,16"}),
                ArgSpec(("--fourier-max-k",), {"type": int, "default": 6}),
                ArgSpec(("--max-generations",), {"type": int, "default": 24}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_stage1_vbar,
        ),
        SubcommandSpec(
            name="disjoint-min-envelope-probe",
            help_text="Run nonlinear min-over-lifts Perron probe T_min^(m) and level-r min(h_r) adversary",
            args=(
                ArgSpec(("--max-m",), {"type": int, "default": 6}),
                ArgSpec(("--max-r",), {"type": int, "default": 13}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_min_envelope,
        ),
        SubcommandSpec(
            name="disjoint-truncation-subshift-audit",
            help_text="Run W3-B dual-weighted finite-cutoff truncation audit, DE-0141 Doob balance, and #626 oracle",
            args=(
                ArgSpec(("--bits",), {"type": str, "default": "10,12,14,16,18"}),
                ArgSpec(("--max-r",), {"type": int, "default": 10}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_truncation_subshift,
        ),
        SubcommandSpec(
            name="disjoint-macro-chain-audit",
            help_text="Run #629 macro-chain resolvent oracle, DE-0339 min-envelope test, and ascending-chain partition audit",
            args=(
                ArgSpec(("--bits",), {"type": str, "default": "10,12,14,16"}),
                ArgSpec(("--max-m",), {"type": int, "default": 5}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_macro_chain_audit,
        ),
        SubcommandSpec(
            name="disjoint-step-algebra-audit",
            help_text="Run #630 Syracuse step algebra, 0^A-free resolvent, Bellman amplification, and 00-free switching audit",
            args=(
                ArgSpec(("--bits",), {"type": str, "default": "10,12,14,16"}),
                ArgSpec(("--max-m",), {"type": int, "default": 4}),
                ArgSpec(("--max-a",), {"type": int, "default": 3}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_step_algebra_audit,
        ),
        SubcommandSpec(
            name="disjoint-cross-prime-audit",
            help_text="Run #631 periodic-multiplier, cross-prime composite Kirchhoff, and 00-free Pillai/block-Horner audit",
            args=(
                ArgSpec(("--bits",), {"type": str, "default": "10,12,14,16"}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_cross_prime_audit,
        ),
        SubcommandSpec(
            name="disjoint-pillai-superblock-audit",
            help_text="Run #632 all-(L,M) 1-pair Pillai finiteness and constant-valuation super-block oracle",
            args=(
                ArgSpec(("--max-lm",), {"type": int, "default": 45}),
                ArgSpec(("--max-m",), {"type": int, "default": 10}),
                ArgSpec(("--glide-bits",), {"type": int, "default": 12}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_pillai_superblock_audit,
        ),
        SubcommandSpec(
            name="disjoint-krasikov-lp-limit",
            help_text="Run exact lift-conserving Krasikov-Lagarias backward-tree LP asymptotic audit (p=3, odd-c, 5x+1)",
            args=(
                ArgSpec(("--max-k",), {"type": int, "default": 7}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_krasikov_lp_limit,
        ),
        SubcommandSpec(
            name="disjoint-krasikov-mdp-policy",
            help_text="Run exact KL <-> T_min MDP lift-policy extraction, DE-0345 b=2 collapse, and digit-memory audit",
            args=(
                ArgSpec(("--max-k",), {"type": int, "default": 7}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_krasikov_mdp_policy,
        ),
        SubcommandSpec(
            name="disjoint-telescoping-min-h",
            help_text="Run exact multi-scale telescoping T_lift, Syracuse min_h scaling, spike-excision, and accelerated-base audit",
            args=(
                ArgSpec(("--max-m",), {"type": int, "default": 12}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_telescoping_min_h,
        ),
        SubcommandSpec(
            name="disjoint-fekete-jensen-escape",
            help_text="Run #638 exact Fekete/martingale oracle, non-Wiener Q_B escape/mixing probe, and 3-adic beam search",
            args=(
                ArgSpec(("--max-b",), {"type": int, "default": 4}),
                ArgSpec(("--no-beam",), {"action": "store_true"}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_fekete_jensen_escape,
        ),
        SubcommandSpec(
            name="disjoint-bellman-spectrum",
            help_text="Run #643 Krasikov-Bellman-Fekete spectral sweep, s*(p, B), and adversary policy extraction",
            args=(
                ArgSpec(("--max-b",), {"type": int, "default": 6}),
                ArgSpec(("--iters",), {"type": int, "default": 240}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_bellman_spectrum,
        ),
        SubcommandSpec(
            name="disjoint-profinite-thread-microscope",
            help_text="Run #645 exact Farkas/Holder oracles, primal nu_B entropy/Renyi-2, greedy policy, and Konig-thread sweep",
            args=(
                ArgSpec(("--max-b",), {"type": int, "default": 8}),
                ArgSpec(("--iters",), {"type": int, "default": 240}),
                ArgSpec(("--primal-iters",), {"type": int, "default": 320}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_profinite_thread,
        ),
        SubcommandSpec(
            name="disjoint-two-map-collatz-ifs",
            help_text="Run #647 exact nu<->sigma bijection, parity-word expansion, primitive-root iff, p=3 vs p=5 s=1 sweep, and Dirichlet char diagnostics",
            args=(
                ArgSpec(("--max-n",), {"type": int, "default": 12}),
                ArgSpec(("--p3-max-b",), {"type": int, "default": 6}),
                ArgSpec(("--p5-max-b",), {"type": int, "default": 4}),
                ArgSpec(("--iters",), {"type": int, "default": 200}),
                ArgSpec(("--char-p3-b",), {"type": int, "default": 5}),
                ArgSpec(("--char-p5-b",), {"type": int, "default": 3}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_two_map_ifs,
        ),
        SubcommandSpec(
            name="disjoint-starvation-dynamics",
            help_text="Run #641 exact oracle, 3-adic minimiser prefix audit, alpha-monotonicity, and spike-capped escape sweep",
            args=(
                ArgSpec(("--max-m",), {"type": int, "default": 10}),
                ArgSpec(("--max-b",), {"type": int, "default": 4}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_starvation_dynamics,
        ),
        SubcommandSpec(
            name="disjoint-general-period-audit",
            help_text="Run #633 arbitrary-period rational-centre finiteness, all-v recurrence, and Wall-2 suffix-min oracle",
            args=(
                ArgSpec(("--max-lm",), {"type": int, "default": 12}),
                ArgSpec(("--max-v",), {"type": int, "default": 5}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_general_period_audit,
        ),
        SubcommandSpec(
            name="disjoint-projective-mahler-covering-audit",
            help_text="Run #640 standalone projective digit-erasure, general-base Kirchhoff, Mahler-Cartier, and covering oracle",
            args=(
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_projective_mahler_covering_audit,
        ),
    ),
    dest_attr="lab_command",
)


def register_lab_disjoint_set_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register disjoint-set `lab` subcommands under `cbr.py lab`."""
    _REGISTRY.register_all(lab_sub)


def dispatch_lab_disjoint_set_command(args: argparse.Namespace) -> bool:
    """Dispatch disjoint-set `lab` subcommands, returning True if handled."""
    return _REGISTRY.dispatch(args)


__all__ = [
    "dispatch_lab_disjoint_set_command",
    "register_lab_disjoint_set_subcommands",
]

# APAF Bioinformatics | cli_lab_disjoint_sets.py | Approved | 2026-12-23
