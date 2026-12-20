"""Declarative loop-free CLI handlers for the `#594` reusable Wu-horizon Python workbench."""

from __future__ import annotations

import argparse
from typing import Dict, Sequence

from .cli_framework import (
    ArgSpec,
    AsciiTable,
    CliCommandRegistry,
    CliOutputEmitter,
    SubcommandSpec,
    format_dict_table as _tbl,
)
from .wall1_lab.adelic_subspace_mitm_and_signed_mellin_probe import AdelicSubspaceMitmAnalyzer
from .wall1_lab.peeling_subspace_and_v3_backbone_probe import PeelingSubspaceBackboneAnalyzer
from .wall1_lab.aperiodic_rigidity_telescoping_probe import AperiodicRigidityTelescopingAnalyzer
from .wall1_lab.baby_a_ordered_sunit_probe import BabyAOrderedSUnitAnalyzer
from .wall1_lab.baby_b_l4_mellin_probe import BabyBL4MellinAnalyzer
from .wall1_lab.baby_c_auxiliary_mahler_probe import BabyCAuxiliaryMahlerAnalyzer
from .wall1_lab.krasikov_dual_workbench import KrasikovDualWorkbenchAnalyzer
from .wall1_lab.ordered_sunit_carry import OrderedSUnitCarryAnalyzer
from .wall1_lab.wu_hypothesis_harness import WuHypothesisHarnessAnalyzer
from .wall1_lab.wu_target_sieve import ResidueClassSieve, WuRecordScanner, WuTargetSieveAnalyzer

_TABLE = AsciiTable()
_EMITTER = CliOutputEmitter()


def _print_wu_sieve(payload: Dict[str, object]) -> None:
    scan: Dict[str, object] = payload["scan"]  # type: ignore[assignment]
    disp: Dict[str, object] = payload["dispersion"]  # type: ignore[assignment]
    raw_d: Dict[str, object] = disp["raw"]  # type: ignore[assignment]
    tail_d: Dict[str, object] = disp["tail"]  # type: ignore[assignment]
    tube: Dict[str, object] = payload["tube_sample"]  # type: ignore[assignment]
    print(
        f"=== #594 Wu Target Sieve (W={scan['window_bits']}, max_x={scan['max_x']}, "
        f"speedup={scan['speedup_factor']}x, checked={scan['checked_candidates']}/{scan['total_odd_seeds']}) ==="
    )
    print(f"Champions: {scan['champions']}")
    print(f"Floors: {scan['floors']}")
    print(
        f"\nTail-Truncated Real-Mellin & Lift Dispersion (L={raw_d['horizon']}, min_z={tail_d['min_z']}):"
    )
    cmp_rows = (
        (
            "raw",
            str(raw_d["n_survivors"]),
            str(raw_d["mellin_mass"]),
            str(raw_d["top_atom_z"]),
            str(raw_d["top_atom_share"]),
        ),
        (
            "tail",
            str(tail_d["n_survivors"]),
            str(tail_d["mellin_mass"]),
            str(tail_d["top_atom_z"]),
            str(tail_d["top_atom_share"]),
        ),
    )
    print(_TABLE.format_table(("mode", "n_surv", "M_alpha", "top_z", "top_share"), cmp_rows))
    mod3_rows = tail_d["mod3_rows"]  # type: ignore[assignment]
    print(
        _TABLE.format_table(
            ("K", "mod3^K", "pi2_cond", "lift_max", "top_res", "H_norm", "occ"),
            tuple(
                map(
                    lambda r: (
                        str(r["k_mod3"]),
                        str(r["modulus"]),
                        str(r["pi2_cond"]),
                        str(r["lift_max"]),
                        str(r["top_residue"]),
                        str(r["lift_entropy_norm"]),
                        str(r["occupied_residues"]),
                    ),
                    mod3_rows,
                )
            ),
        )
    )
    print(
        f"\nTube check (x0={tube['x0']}, steps={tube['steps_checked']}, viols={tube['tube_viols']}, "
        f"max_norm_ratio={tube['max_norm_ratio']}, peak_y={tube['peak_y']})"
    )


def _handle_wu_sieve(ns: argparse.Namespace) -> None:
    az = WuTargetSieveAnalyzer(window_bits=ns.window_bits, l_cap=ns.l_cap)
    scan = az.scan_champions(max_x=1 << ns.max_record_bits)
    disp = az.windowed_mellin_dispersion_profile(
        horizon=ns.horizon_l,
        min_z=ns.min_z,
        max_z=1 << ns.window_max_bits,
        max_k_mod3=ns.max_k_mod3,
    )
    tube = az.polynomial_tube_profile(x0=27, horizon=58)
    payload = {"scan": scan, "dispersion": disp, "tube_sample": tube}
    _EMITTER.emit(payload, as_json=ns.json, printer=_print_wu_sieve)


def _print_wu_sunit(payload: Dict[str, object]) -> None:
    print(f"=== #594 Ordered {{2, a}}-Unit & Bi-Radix Tube Rigidity (exact_viols={payload['exact_viols']}) ===")
    rows = payload["rows"]  # type: ignore[assignment]
    print(
        _TABLE.format_table(
            ("label", "L", "k", "terms", "ok", "v2_mu", "v3_mu", "k3_nz", "lag1", "tube", "lam_min", "conv", "s2", "s3"),
            tuple(
                map(
                    lambda r: (
                        str(r["label"]),
                        str(r["horizon"]),
                        str(r["k_runs"]),
                        str(r["n_unit_terms"]),
                        "Y" if r["exact_holds"] else "N",
                        str(r["mean_prefix_v2"]),
                        str(r["mean_prefix_v3"]),
                        str(r["k3_nonzero_frac"]),
                        str(r["ur_lag1_corr"]),
                        str(r["tube_max_norm"]),
                        str(r["min_lambda_t"]),
                        str(r["conv_hits"]),
                        str(r["s2_dens"]),
                        str(r["s3_dens"]),
                    ),
                    rows,
                )
            ),
        )
    )


def _handle_wu_sunit(ns: argparse.Namespace) -> None:
    sieve = ResidueClassSieve.build(window_bits=min(12, ns.max_record_bits), a_val=3, c_val=1)
    scan = WuRecordScanner(sieve=sieve, l_cap=ns.l_cap).scan_champions_sieved(max_x=1 << ns.max_record_bits)
    champs = scan["champions"]  # type: ignore[arg-type]
    payload = OrderedSUnitCarryAnalyzer().compare_foils(champs, max_horizon=ns.max_horizon)  # type: ignore[arg-type]
    _EMITTER.emit(payload, as_json=ns.json, printer=_print_wu_sunit)


def _print_wu_krasikov_dual(payload: Dict[str, object]) -> None:
    print(
        f"=== #594 Coupled Krasikov-Lagarias Dual (alpha={payload['alpha']}, K={payload['k_mod3']}, "
        f"excise={payload['excise_mode']}, weights_ok={payload['weights_certified']}, scipy={payload['has_scipy']}) ==="
    )
    rows = payload["rows"]  # type: ignore[assignment]
    print(
        _TABLE.format_table(
            ("mode", "V", "E", "karp", "lin_est", "exact_rho", "cert", "pert_rej", "cyc_cls", "S", "m", "x_fp"),
            tuple(
                map(
                    lambda r: (
                        str(r["state_mode"]),
                        str(r["n_states"]),
                        str(r["n_edges"]),
                        str(r["karp_rho"]),
                        str(r["linear_rho_est"]),
                        str(r["exact_rho_bound"]),
                        "Y" if r["exact_certified"] else "N",
                        "Y" if r["perturbation_rejected"] else "N",
                        str(r["witness"]["classification"]) if r["witness"] else "NONE",
                        str(r["witness"]["period_s"]) if r["witness"] else "-",
                        str(r["witness"]["m_ones"]) if r["witness"] else "-",
                        str(r["witness"]["exact_fixed_point"]) if r["witness"] else "-",
                    ),
                    rows,
                )
            ),
        )
    )


def _handle_wu_krasikov_dual(ns: argparse.Namespace) -> None:
    modes = (
        ("mod3", "mod3_mod2", "mod3_surplus", "mod3_arch")
        if ns.state_mode == "all"
        else (ns.state_mode,)
    )
    payload = KrasikovDualWorkbenchAnalyzer(
        alpha_num=ns.alpha_num,
        alpha_den=ns.alpha_den,
    ).benchmark(
        state_modes=modes,
        k_mod3=ns.max_k_mod3,
        j_mod2=ns.j_mod2,
        surplus_bins=ns.surplus_bins,
        arch_bands=ns.arch_bands,
        excise_mode=ns.excise_mode,
    )
    _EMITTER.emit(payload, as_json=ns.json, printer=_print_wu_krasikov_dual)


def _print_wu_screen(payload: Dict[str, object]) -> None:
    print(f"=== #594 Wu Hypothesis Screening Harness (horizon={payload['horizon']}, max_rec_bits={payload['max_record_bits']}) ===")
    rows = payload["rows"]  # type: ignore[assignment]
    print(
        _TABLE.format_table(
            ("hypothesis", "pass", "wu16_k", "mod3_k", "champ_fp", "np_fps", "f1a_sym", "f1d_cpl"),
            tuple(
                map(
                    lambda r: (
                        str(r["hypothesis_name"]),
                        "Y" if r["overall_passed"] else "N",
                        f"{r['wu_killed_count']}/16",
                        f"{r['mod3_killed_count']}/26",
                        str(r["champion_fp_count"]),
                        str(r["nonperiodic_3x1_fps"]),
                        "Y" if r["foil1a_symmetric"] else "N",
                        "Y" if r["foil1d_coupled"] else "N",
                    ),
                    rows,
                )
            ),
        )
    )


def _handle_wu_screen(ns: argparse.Namespace) -> None:
    payload = WuHypothesisHarnessAnalyzer(
        horizon=ns.horizon,
        max_record_bits=ns.max_record_bits,
    ).benchmark_reference_suite(export_rust_json=ns.export_rust_json)
    _EMITTER.emit(payload, as_json=ns.json, printer=_print_wu_screen)


def _print_baby_a_sunit(payload: Dict[str, object]) -> None:
    print(
        f"=== Baby Problem A Ordered {{2,3}}-Unit Probe "
        f"(verdict={payload['verdict']}, exact_viols={payload['exact_viols']}, top_champ={payload['top_champion']}) ==="
    )
    print("\n[1] d-Step Eliminated Run-Pairs & Multi-Step 2-Adic Shift Lock:")
    elim_rows = payload["d_step_elimination"]  # type: ignore[assignment]
    print(
        _TABLE.format_table(
            ("label", "L", "viols", "d1_m", "d2_m", "d3_m", "th_min", "th_mu", "od2", "sh_px", "th<=.4", "lq_sh"),
            tuple(
                map(
                    lambda r: (
                        str(r["label"]),
                        str(r["horizon"]),
                        str(r["exact_viols"]),
                        str(r["d1_eff_mult"]),
                        str(r["d2_eff_mult"]),
                        str(r["d3_eff_mult"]),
                        str(r["min_theta_s"]),
                        str(r["mean_theta_s"]),
                        str(r["mean_overdet_d2"]),
                        str(r["shift_max_proxy"]),
                        str(r["shift_theta_le_04"]),
                        str(r["shift_logq_share"]),
                    ),
                    elim_rows,
                )
            ),
        )
    )
    print("\n[2] Zero-Run Fugacity Krasikov Dual (mod3_fugacity):")
    fug_rows = payload["fugacity_mod3"]["rows"]  # type: ignore[assignment]
    print(
        _TABLE.format_table(
            ("excise", "K", "lam", "V", "karp_rho", "lt1", "cls", "S", "m", "word"),
            tuple(
                map(
                    lambda r: (
                        str(r["excise_mode"]),
                        str(r["k_mod3"]),
                        str(r["lambda"]),
                        str(r["n_states"]),
                        str(r["karp_rho"]),
                        "Y" if r["lt_1"] else "N",
                        str(r["witness"]["classification"]) if r["witness"] else "NONE",
                        str(r["witness"]["period_s"]) if r["witness"] else "-",
                        str(r["witness"]["m_ones"]) if r["witness"] else "-",
                        str(r["witness"]["word_str"]) if r["witness"] else "-",
                    ),
                    fug_rows,
                )
            ),
        )
    )
    print("\n[3] Analytic 1^{S-1} 0 Family Limit Under Fugacity lambda:")
    asym_rows = payload["one_run_asymptotics"]  # type: ignore[assignment]
    print(
        _TABLE.format_table(
            ("lam", "w1_lim", "S=5", "S=13", "S=21", "S=55", "S=144", "first_S>=1"),
            tuple(
                map(
                    lambda r: (
                        str(r["lambda"]),
                        str(r["limit_w1"]),
                        str(r["weights_by_S"]["5"]),
                        str(r["weights_by_S"]["13"]),
                        str(r["weights_by_S"]["21"]),
                        str(r["weights_by_S"]["55"]),
                        str(r["weights_by_S"]["144"]),
                        str(r["first_S_ge_1"]),
                    ),
                    asym_rows,
                )
            ),
        )
    )
    print("\n[4] Fixed-(L,k,m) & Small-z Tube Bi-Radix Rank/Minor Valuations:")
    snf_rows = payload["fixed_slice_snf"]["rows"]  # type: ignore[assignment]
    print(
        _TABLE.format_table(
            ("slice", "n", "cols", "+1(Q,2,3)", "+1(v2,v3)", "-1(v2,v3)", "5x1(v2,v3)", "rnd(v2,v3)", "dv2", "dv3"),
            tuple(
                map(
                    lambda r: (
                        str(r["slice_label"]),
                        str(r["n_points"]),
                        str(r["n_cols"]),
                        str(r["pos_ranks"]),
                        str(r["pos_v2_v3"]),
                        str(r["neg_v2_v3"]),
                        str(r["f5_v2_v3"]),
                        str(r["rand_v2_v3"]),
                        str(r["delta_v2_vs_rand"]),
                        str(r["delta_v3_vs_rand"]),
                    ),
                    snf_rows,
                )
            ),
        )
    )
    print("\n[5] Wu Hypothesis Screening Summary:")
    scr_rows = payload["screening"]  # type: ignore[assignment]
    print(
        _TABLE.format_table(
            ("hypothesis", "pass", "wu16_k", "mod3_k", "champ_fp", "np_fps"),
            tuple(
                map(
                    lambda r: (
                        str(r["hypothesis_name"]),
                        "Y" if r["overall_passed"] else "N",
                        f"{r['wu_killed_count']}/16",
                        f"{r['mod3_killed_count']}/26",
                        str(r["champion_fp_count"]),
                        str(r["nonperiodic_3x1_fps"]),
                    ),
                    scr_rows,
                )
            ),
        )
    )


def _handle_baby_a_sunit(ns: argparse.Namespace) -> None:
    payload = BabyAOrderedSUnitAnalyzer(
        max_record_bits=ns.max_record_bits,
        l_cap=ns.l_cap,
    ).run_all(
        max_horizon_l=ns.max_horizon_l,
        max_k_mod3=ns.max_k_mod3,
    )
    _EMITTER.emit(payload, as_json=ns.json, printer=_print_baby_a_sunit)


def _print_baby_c_mahler(payload: Dict[str, object]) -> None:
    p1: Dict[str, object] = payload["pillar1_hasse_jets"]  # type: ignore[assignment]
    p2: Dict[str, object] = payload["pillar2_hermite_pade"]  # type: ignore[assignment]
    p3: Dict[str, object] = payload["pillar3_complex_mahler"]  # type: ignore[assignment]
    p4: Dict[str, object] = payload["pillar4_root_chain_wu"]  # type: ignore[assignment]
    print(
        f"=== Baby Problem C Auxiliary/Hermite-Pade/Complex-Mahler Probe "
        f"(exact_viols={payload['exact_viols']}, verdict={payload['verdict']}, top_champ={payload['top_champion']}) ==="
    )
    print(f"\nPillar 1: Hasse-Derivative s=2 Coupled Jets (viols={p1['exact_viols']}, any_beats={p1['any_beats_controls']})")
    print(
        _TABLE.format_table(
            ("L", "kind", "pos(q,2,3,v)", "neg(q,v)", "f5(q,v)", "f1d(q,v)", "rand(q,v)", "rk_def", "beats"),
            tuple(
                map(
                    lambda r: (
                        str(r["L"]),
                        str(r["kind"]),
                        str(r["pos"]),
                        str(r["neg"]),
                        str(r["f5"]),
                        str(r["f1d"]),
                        str(r["rand"]),
                        str(r["rk_def"]),
                        "Y" if r["beats"] else "N",
                    ),
                    p1["rows"],  # type: ignore[arg-type]
                )
            ),
        )
    )
    print(f"\nPillar 2: Type-I Hermite-Pade & Casoratian (viols={p2['exact_viols']}, all_mono={p2['all_mono_ok']})")
    print(
        _TABLE.format_table(
            ("label", "D", "cas0_frac", "ker_dim", "h_bits", "rem_log", "rem/h"),
            tuple(
                map(
                    lambda r: (
                        str(r["label"]),
                        str(r["D"]),
                        str(r["cas0_frac"]),
                        str(r["ker_dim"]),
                        str(r["h_bits"]),
                        str(r["rem_log"]),
                        str(r["rem_over_h"]),
                    ),
                    p2["rows"],  # type: ignore[arg-type]
                )
            ),
        )
    )
    print(f"\nPillar 3: Two-Scale Mahler & Z_3^hat Fourier-Mellin (viols={p3['exact_viols']}, pi2_crit={p3['pi2_crit_share']}, beats_rand={p3['beats_random_multiscale']})")
    print(
        _TABLE.format_table(
            ("L", "card", "pos_max(3,5,7,9,11,27)", "rand_max(3,5,7,9,11,27)", "ratio_m27"),
            tuple(
                map(
                    lambda r: (
                        str(r["L"]),
                        str(r["card"]),
                        str(r["pos_max"]),
                        str(r["rand_max"]),
                        str(r["ratio_m27"]),
                    ),
                    p3["mahler_rows"],  # type: ignore[arg-type]
                )
            ),
        )
    )
    print(f"  Operator SR (uniform): {p3['operator_rows']}")
    print(f"  Dirac 1^(S-1)0 eigen: {p3['rational_eigen_rows']}")
    print(
        _TABLE.format_table(
            ("L", "n_surv", "mu_min", "pi2", "|mhat_3|", "|mhat_9|", "-log2(ML)/L"),
            tuple(
                map(
                    lambda r: (
                        str(r["L"]),
                        str(r["n_surv"]),
                        str(r["mu_min"]),
                        str(r["pi2"]),
                        str(r["mhat_3"]),
                        str(r["mhat_9"]),
                        str(r["neg_log2_ml_over_l"]),
                    ),
                    p3["truncated_mellin_rows"],  # type: ignore[arg-type]
                )
            ),
        )
    )
    print(
        f"\nPillar 4: Root-Chain Forest & Wu Screen (viols={p4['exact_viols']}, roots={p4['checked_roots']}, "
        f"min_chain_pi2_v1={p4['min_chain_pi2_v1']} > {p4['pi2_crit_share']}, v2={p4['min_chain_pi2_v2']}, any_wu_passed={p4['any_wu_passed']})"
    )
    print(f"  mod 3^D survival: {p4['mod3d_rows']}")
    print(
        _TABLE.format_table(
            ("hypothesis", "pass", "wu16_k", "mod3_k", "champ_fp", "np_fps"),
            tuple(
                map(
                    lambda r: (
                        str(r["hypothesis_name"]),
                        "Y" if r["overall_passed"] else "N",
                        f"{r['wu_killed_count']}/16",
                        f"{r['mod3_killed_count']}/26",
                        str(r["champion_fp_count"]),
                        str(r["nonperiodic_3x1_fps"]),
                    ),
                    p4["wu_screening"],  # type: ignore[arg-type]
                )
            ),
        )
    )


def _handle_baby_c_mahler(ns: argparse.Namespace) -> None:
    payload = BabyCAuxiliaryMahlerAnalyzer(
        max_record_bits=ns.max_record_bits,
        l_cap=ns.l_cap,
    ).run_all(
        max_tree_l=ns.max_tree_l,
        max_k_mod3=ns.max_k_mod3,
        max_pade_deg=ns.max_pade_deg,
    )
    _EMITTER.emit(payload, as_json=ns.json, printer=_print_baby_c_mahler)


def _print_baby_b_mellin(payload: Dict[str, object]) -> None:
    p1: Dict[str, object] = payload["l4_parallelogram"]  # type: ignore[assignment]
    p2: Dict[str, object] = payload["single_slice_mellin"]  # type: ignore[assignment]
    p3: Dict[str, object] = payload["clearance_ladder"]  # type: ignore[assignment]
    p4: Dict[str, object] = payload["signed_top_band"]  # type: ignore[assignment]
    print(f"=== Baby Problem B (#595): exact_viols={payload['exact_viols']}, verdict={payload['verdict']} ===")
    print(
        f"1. L^4 Twin-Parallelogram: viols={p1['exact_viols']} (l2q={p1['l2q_viols']}, "
        f"tw={p1['twisted_l4_viols']}, s4={p1['s4_diff_l4_viols']}), "
        f"max_ratio={p1['max_s4_diff_ratio']}, gain@{p1['max_bits']}={p1['gain_at_max_bits']}x"
    )
    print(
        f"2. Single-Slice Discrete-DFT Mellin: viols={p2['exact_viols']} "
        f"(dft_err={p2['dft_extract_max_err']:.2e}, conv_err={p2['binom_conv_max_err']:.2e}, "
        f"win_viols={p2['coset_window_viols']})"
    )
    print("3. Unconditional Bit-Clearance Ladder:")
    l_rows = tuple(
        map(
            lambda r: (
                str(r["delta"]),
                str(r["alpha_593_mu"]),
                str(r["alpha_593_V"]),
                str(r["alpha_595_mu_l4"]),
                str(r["alpha_595_slice_l4"]),
                str(r["ceiling_slice_g4_0"]),
                f"{r['gap_cut_vs_593_V']}x",
            ),
            p3["rows"],  # type: ignore[arg-type]
        )
    )
    print(_TABLE.format_table(("delta", "593_mu", "593_V", "595_mu", "595_H", "ceil_H", "cut"), l_rows))
    print(
        f"   Headroom@0.06={p3['headroom_exhausted_delta006']} | "
        f"Pointwise L1@0.06: {p3['pointwise_l1_593_delta006']} -> {p3['pointwise_l1_l4_delta006']}"
    )
    print(
        f"4. Signed Top-3.63% Probe: viols={p4['exact_viols']}, "
        f"antisym_err={p4['foil1a_antisym_max_err']:.2e}, "
        f"blocked={p4['signed_top_band_still_blocked']}, wu={p4['wu_screen_summary']}"
    )


def _handle_baby_b_mellin(ns: argparse.Namespace) -> None:
    payload = BabyBL4MellinAnalyzer.run_full_audit(
        max_bits=ns.max_bits,
        max_slice_bits=ns.max_slice_bits,
    )
    _EMITTER.emit(payload, as_json=ns.json, printer=_print_baby_b_mellin)


def _print_aperiodic_telescoping(payload: Dict[str, object]) -> None:
    p1: Dict[str, object] = payload["pillar1_telescoping"]  # type: ignore[assignment]
    p2: Dict[str, object] = payload["pillar2_furstenberg"]  # type: ignore[assignment]
    p3: Dict[str, object] = payload["pillar3_slice_stepanov_cz"]  # type: ignore[assignment]
    p4: Dict[str, object] = payload["pillar4_pointwise_mod3"]  # type: ignore[assignment]
    print(f"=== Post-#595 Aperiodic Telescoping & Baby A/C Round 2: exact_viols={payload['exact_viols']}, verdict={payload['verdict']} ===")
    print(
        f"1. Arbitrary-k Telescoping: viols={p1['exact_viols']} (recip={p1['recip_viols']}, "
        f"sign={p1['sign_viols']}, plat={p1['plateau_viols']}), wu={p1['wu_screen_summary']}"
    )
    print(
        _TABLE.format_table(
            ("label", "k", "Qmat", "span", "recip", "logBd"),
            tuple(
                map(
                    lambda r: (
                        str(r["label"]),
                        str(r["k_runs"]),
                        str(r["best_Qmat"]),
                        str(r["best_span"]),
                        str(r["even_recip_sum"]),
                        str(r["recip_log_bound"]),
                    ),
                    p1["rows"],  # type: ignore[arg-type]
                )
            ),
        )
    )
    print(f"2. Single-Orbit Furstenberg Scenery: viols={p2['exact_viols']}, wu={p2['wu_screen_summary']}")
    print(
        _TABLE.format_table(
            ("label", "L", "H_norm", "tv_def", "max_mode"),
            tuple(
                map(
                    lambda r: (
                        str(r["label"]),
                        str(r["L"]),
                        str(r["H_norm"]),
                        str(r["tv_skew_defect"]),
                        str(r["max_fourier_mode"]),
                    ),
                    p2["rows"],  # type: ignore[arg-type]
                )
            ),
        )
    )
    print(f"3. 3-Way Slice-Rank, CZ, & Stepanov s=3 (maxL={p3['max_tensor_l']}): viols={p3['exact_viols']}")
    print(
        _TABLE.format_table(
            ("L", "dims", "words", "pos(Q,2,3)", "negQ", "rnd(Q,2,3)"),
            tuple(
                map(
                    lambda r: (
                        str(r["L"]),
                        str(r["dims"]),
                        str(r["n_words"]),
                        f"({r['pos_rk_qq']},{r['pos_rk_f2']},{r['pos_rk_f3']})",
                        str(r["neg_rk_qq"]),
                        f"({r['rnd_rk_qq']},{r['rnd_rk_f2']},{r['rnd_rk_f3']})",
                    ),
                    p3["tensor_rows"],  # type: ignore[arg-type]
                )
            ),
        )
    )
    print(
        f"4. #595 Pointwise & Mod-3 Split: viols={p4['exact_viols']}, "
        f"eta_mu={p4['eta_max_mu']}, eta_slice={p4['eta_max_slice']}, int_viols={p4['interval_viols']}"
    )
    print(
        _TABLE.format_table(
            ("B", "k", "winL2/mn", "|s_all|/mn", "|s_m0|/mn", "cs_m0/mn", "|s_m12|/mn", "cs_m12/mn"),
            tuple(
                map(
                    lambda r: (
                        str(r["B"]),
                        str(r["k"]),
                        str(r["winL2_over_main"]),
                        str(r["abs_s_all_over_main"]),
                        str(r["abs_s_m0_over_main"]),
                        str(r["cs_m0_over_main"]),
                        str(r["abs_s_m12_over_main"]),
                        str(r["cs_m12_over_main"]),
                    ),
                    p4["split_rows"],  # type: ignore[arg-type]
                )
            ),
        )
    )


def _handle_aperiodic_telescoping(ns: argparse.Namespace) -> None:
    payload = AperiodicRigidityTelescopingAnalyzer.run_full_audit(
        max_tensor_l=ns.max_tensor_l,
        max_bits=ns.max_bits,
    )
    _EMITTER.emit(payload, as_json=ns.json, printer=_print_aperiodic_telescoping)


def _print_adelic_subspace_mitm(payload: Dict[str, object]) -> None:
    p1 = payload["pillar1_adelic_subspace"]  # type: ignore[assignment]
    p2 = payload["pillar2_aperiodic_sumprod"]  # type: ignore[assignment]
    p3 = payload["pillar3_mitm_collision"]  # type: ignore[assignment]
    p4 = payload["pillar4_signed_v3_peeling"]  # type: ignore[assignment]
    print(f"=== Round-3 Adelic Subspace, MITM, & Signed v_3 Peeling (verdict={payload['verdict']}, exact_viols={payload['exact_viols']}) ===")
    print(
        f"1. Multi-Run (2d+1) S-Adic Product: viols={p1['exact_viols']}, mersenne_viols={p1['mersenne_viols']}, "
        f"even_u_max={p1['even_u_max_ratio']}, base_584={p1['growth_base_584']}, "
        f"n3_eps0={p1['growth_base_n3_eps0']}, n3_eps01={p1['growth_base_n3_eps01']}"
    )
    print(_tbl(
        ("label", "d", "d_cross", "log2PiEx", "log2PiBd", "logPi/H", "w/ES"),
        ("label", "d_avail", "d_cross_005", "log2_pi_exact_d", "log2_pi_bound_d", "log2_pi_over_logH", "word_vs_es_log2"),
        p1["rows"], default="-",  # type: ignore[arg-type]
    ))
    print(f"   WuScreen(d1_deficit): wu={p1['wu_screen_summary']}")  # type: ignore[index]
    print(f"2. #596 Aperiodic Partition, Local-Time, & Sum-Product: viols={p2['exact_viols']}")
    print(_tbl(
        ("label", "n_A", "aper", "add_dbl", "mul_dbl", "E+/n^3", "E*/n^3"),
        ("label", "n_A", "aperiodic", "add_dbl", "mul_dbl", "E_plus_n3", "E_mul_n3"),
        p2["rows"],  # type: ignore[arg-type]
    ))
    print(_tbl(("hankel", "det4", "det6", "det8", "det10"), ("label", "det4", "det6", "det8", "det10"), p2["hankel_rows"]))  # type: ignore[arg-type]
    print(f"   WuScreen(emul_gt_025): wu={p2['wu_screen_summary']}")  # type: ignore[index]
    print(f"3. Past-Future MITM Lock & Collision Spectrum: viols={p3['exact_viols']}")
    print(_tbl(("label", "L", "locked", "phi_mitm"), ("label", "L", "locked_splits", "phi_mitm"), p3["lock_rows"]))  # type: ignore[arg-type]
    print(_tbl(
        ("L", "pref", "suff", "coll", "rnd", "low", "rnd_low", "sv1", "sv1_rnd", "sv1_low"),
        ("L", "n_pref", "n_suff", "coll_all", "coll_rnd", "coll_low", "coll_rnd_low", "sv1_ratio_all", "sv1_ratio_rnd", "sv1_ratio_low"),
        p3["collision_rows"],  # type: ignore[arg-type]
    ))
    print(
        f"4. Signed v_3(r) Peeling on #595 Top Band (maxB={p4['max_bits']}): "
        f"viols={p4['exact_viols']}, best_cs={p4['best_cs_total_over_main']}, any_lt1={p4['any_peeled_cs_below_1']}"
    )
    print(_tbl(
        ("B", "k", "|s_tot|", "cs_tot", "s_v0", "cs_v0", "s_v1", "cs_v1", "s_v2p", "cs_v2p"),
        ("B", "k", "abs_s_tot", "cs_tot", "s_v0", "cs_v0", "s_v1", "cs_v1", "s_v2p", "cs_v2p"),
        p4["rows"],  # type: ignore[arg-type]
    ))


def _handle_adelic_subspace_mitm(ns: argparse.Namespace) -> None:
    payload = AdelicSubspaceMitmAnalyzer.run_full_audit(
        max_d=ns.max_d,
        max_bits=ns.max_bits,
    )
    _EMITTER.emit(payload, as_json=ns.json, printer=_print_adelic_subspace_mitm)


def _print_peeling_subspace_backbone(payload: Dict[str, object]) -> None:
    p1: Dict[str, object] = payload["pillar1_two_adic_peeling"]  # type: ignore[assignment]
    p2: Dict[str, object] = payload["pillar2_regime_b_case2"]  # type: ignore[assignment]
    p3: Dict[str, object] = payload["pillar3_full_v3_backbone"]  # type: ignore[assignment]
    p4: Dict[str, object] = payload["pillar4_small_q_mersenne"]  # type: ignore[assignment]
    print(
        f"=== Round-4 2-Adic Peeling Subspace (#598) & v_3 Backbone Probe "
        f"(exact_viols={payload['exact_viols']}, verdict={payload['verdict']}) ==="
    )
    print(f"\n1. Unconditional 2-Adic Peeling Oracle (viols={p1['exact_viols']}, mult_eps001={p1['multiplier_eps001']} < 2):")
    print(_tbl(
        ("label", "max_d", "h_v", "prim_v", "thmA_v", "thmB_v", "M_v"),
        ("label", "max_d_checked", "height_viols", "prim_viols", "thm_a_viols", "thm_b_viols", "small_m_viols"),
        p1["rows"],  # type: ignore[arg-type]
    ))
    print(f"\n2. Regime-B Case-2 Collapse & Residual (viols={p2['exact_viols']}, max_d={p2['max_d']}):")
    print(_tbl(
        ("label", "d", "h_min", "log2_uncoll", "log2_coll", "coll+ud", "ok"),
        ("label", "d", "h_min", "log2_uncoll", "log2_coll", "coll_plus_ud", "exact_ok"),
        p2["rows"],  # type: ignore[arg-type]
    ))
    print(f"   WuScreen: {p2['screening'][0]}")  # type: ignore[index]
    print(
        f"\n3. Full-Depth v_3(r) & Pure 3^v Backbone (viols={p3['exact_viols']}, "
        f"maxB={p3['max_bits']}, off_cs_lt1={p3['any_off_backbone_cs_below_1']}):"
    )
    print(_tbl(
        ("B", "k", "s_tot", "s_pure", "cs_pure", "s_off", "cs_off", "cs_v0", "cs_v1", "cs_v2", "cs_v3p", "phys_pm"),
        ("B", "k", "s_tot", "s_pure", "cs_pure", "s_off", "cs_off", "cs_v0", "cs_v1", "cs_v2", "cs_v3p", "phys_pm"),
        p3["rows"],  # type: ignore[arg-type]
    ))
    print("   Backbone |mu_B(3^v)|^2 / E[|mu_B|^2] vs. 3^{0.90431 v}:")
    print(_tbl(
        ("v", "r_3v", "emp_ratio", "pred", "emp/pred"),
        ("v", "r_3v", "emp_ratio", "pred_3_090431v", "emp_over_pred"),
        p3["backbone_scaling_rows"],  # type: ignore[arg-type]
    ))
    print(f"\n4. Extended Small-q Mod-8 Mersenne Reflection (viols={p4['exact_viols']}, max_u={p4['max_u_checked']}):")
    print(_tbl(
        ("q", "q%8", "eq3_n", "eq3_v", "max_r", "max_u1", "mean_r"),
        ("q", "q_mod8", "eq3_count", "eq3_viols", "max_r", "max_u1", "mean_r"),
        p4["rows"],  # type: ignore[arg-type]
    ))
    print(f"   WuScreen: {p4['screening'][0]}")  # type: ignore[index]


def _handle_peeling_subspace_backbone(ns: argparse.Namespace) -> None:
    payload = PeelingSubspaceBackboneAnalyzer.run_full_audit(
        max_d=ns.max_d,
        max_bits=ns.max_bits,
        max_u=ns.max_u,
    )
    _EMITTER.emit(payload, as_json=ns.json, printer=_print_peeling_subspace_backbone)


_WU_WORKBENCH_REGISTRY = CliCommandRegistry(
    specs=(
        SubcommandSpec(
            name="wu-sieve",
            help_text="Run #594 prefix-sieved record scanner, tail-truncated Mellin dispersion, and tube check",
            args=(
                ArgSpec(("--window-bits",), {"type": int, "default": 14, "help": "2-adic sieve prefix width W (default 14)"}),
                ArgSpec(("--max-record-bits",), {"type": int, "default": 18, "help": "Scan odd seeds < 2^B (default 18)"}),
                ArgSpec(("--min-z",), {"type": int, "default": 31, "help": "Tail cutoff X excising z < X (default 31)"}),
                ArgSpec(("--horizon-l",), {"type": int, "default": 24, "help": "Horizon L for windowed Z_L^(+1) (default 24)"}),
                ArgSpec(("--window-max-bits",), {"type": int, "default": 15, "help": "Upper bound 2^Wmax for windowed Z_L^(+1) (default 15)"}),
                ArgSpec(("--max-k-mod3",), {"type": int, "default": 4, "help": "Max K for conditional mod-3^K lift dispersion (default 4)"}),
                ArgSpec(("--l-cap",), {"type": int, "default": 600, "help": "Ballot horizon cap (default 600)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_wu_sieve,
        ),
        SubcommandSpec(
            name="wu-sunit",
            help_text="Run #594 Front A ordered {2,a}-unit decomposition and Front C bi-radix tube rigidity benchmark",
            args=(
                ArgSpec(("--max-record-bits",), {"type": int, "default": 16, "help": "Max bit-width for 3x+1 champions (default 16)"}),
                ArgSpec(("--max-horizon",), {"type": int, "default": 200, "help": "Max orbit horizon per benchmark case (default 200)"}),
                ArgSpec(("--l-cap",), {"type": int, "default": 600, "help": "Ballot horizon cap (default 600)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_wu_sunit,
        ),
        SubcommandSpec(
            name="wu-krasikov-dual",
            help_text="Run #594 Front B coupled-state Krasikov-Lagarias dual and exact Fraction verifier",
            args=(
                ArgSpec(("--state-mode",), {"choices": ("all", "mod3", "mod3_mod2", "mod3_surplus", "mod3_arch"), "default": "all", "help": "Product state space (default all)"}),
                ArgSpec(("--max-k-mod3",), {"type": int, "default": 3, "help": "Exponent K for mod 3^K (default 3)"}),
                ArgSpec(("--j-mod2",), {"type": int, "default": 2, "help": "Exponent J for mod 2^J coupling (default 2)"}),
                ArgSpec(("--surplus-bins",), {"type": int, "default": 8, "help": "Discrete surplus bins (default 8)"}),
                ArgSpec(("--arch-bands",), {"type": int, "default": 4, "help": "Archimedean zero-wrap bands (default 4)"}),
                ArgSpec(("--alpha-num",), {"type": int, "default": 1488, "help": "Rational alpha numerator (default 1488)"}),
                ArgSpec(("--alpha-den",), {"type": int, "default": 1000, "help": "Rational alpha denominator (default 1000)"}),
                ArgSpec(("--excise-mode",), {"choices": ("none", "neg1", "int_cycles", "small_rat6"), "default": "int_cycles", "help": "Excised mod-3^K cycle set (default int_cycles)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_wu_krasikov_dual,
        ),
        SubcommandSpec(
            name="wu-screen",
            help_text="Run #594 unified hypothesis screening harness against dual FoilGates and champions",
            args=(
                ArgSpec(("--max-record-bits",), {"type": int, "default": 14, "help": "Max bit-width for champion FP check (default 14)"}),
                ArgSpec(("--horizon",), {"type": int, "default": 600, "help": "Wu gate horizon L (default 600)"}),
                ArgSpec(("--export-rust-json",), {"action": "store_true", "help": "Include rust_sieve treadmill-audit payloads"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_wu_screen,
        ),
        SubcommandSpec(
            name="baby-a-sunit",
            help_text="Run Baby Problem A ordered {2,3}-unit probe (d-step elimination, k-null, fugacity dual, SNF)",
            args=(
                ArgSpec(("--max-horizon-l",), {"type": int, "default": 20, "help": "Max horizon L for exact k-stratified tree (default 20)"}),
                ArgSpec(("--max-record-bits",), {"type": int, "default": 16, "help": "Max bit-width for 3x+1 champions (default 16)"}),
                ArgSpec(("--max-k-mod3",), {"type": int, "default": 5, "help": "Max K for mod-3^K fugacity sweep (default 5)"}),
                ArgSpec(("--l-cap",), {"type": int, "default": 600, "help": "Ballot horizon cap (default 600)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_baby_a_sunit,
        ),
        SubcommandSpec(
            name="baby-c-mahler",
            help_text="Run Baby Problem C probe (Hasse s=2 jets, Hermite-Pade/Casoratian, complex Z_3^hat Mahler-Mellin, root chains)",
            args=(
                ArgSpec(("--max-tree-l",), {"type": int, "default": 14, "help": "Max horizon L for exact ballot tree audits (default 14)"}),
                ArgSpec(("--max-record-bits",), {"type": int, "default": 17, "help": "Max bit-width for truncated real-Mellin scan (default 17)"}),
                ArgSpec(("--max-k-mod3",), {"type": int, "default": 3, "help": "Max K for Z_3^hat complex operator (default 3)"}),
                ArgSpec(("--max-pade-deg",), {"type": int, "default": 3, "help": "Max degree D for Type-I Hermite-Pade (default 3)"}),
                ArgSpec(("--l-cap",), {"type": int, "default": 600, "help": "Ballot horizon cap (default 600)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_baby_c_mahler,
        ),
        SubcommandSpec(
            name="baby-b-mellin",
            help_text="Run Baby Problem B (#595) L^4 twin-parallelogram, single-slice binomial Mellin, and top-3.63% signed probe",
            args=(
                ArgSpec(("--max-bits",), {"type": int, "default": 16, "help": "Max bit-width B for mu_B L^4 and top-band audits (default 16)"}),
                ArgSpec(("--max-slice-bits",), {"type": int, "default": 14, "help": "Max bit-width B for Hamming slice audits (default 14)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_baby_b_mellin,
        ),
        SubcommandSpec(
            name="aperiodic-telescoping",
            help_text="Run post-#595 arbitrary-k telescoping, Furstenberg scenery, 3-way slice-rank, Stepanov s=3, CZ, & pointwise mod-3 probe",
            args=(
                ArgSpec(("--max-tensor-l",), {"type": int, "default": 12, "help": "Max horizon L for 3-way slice-rank & Stepanov s=3 (default 12)"}),
                ArgSpec(("--max-bits",), {"type": int, "default": 16, "help": "Max bit-width B for mod-3 top-shell split (default 16)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_aperiodic_telescoping,
        ),
        SubcommandSpec(
            name="adelic-subspace-mitm",
            help_text="Run Round-3 (2d+1) S-adic product, Mersenne reflection, #596 partition/local-time, MITM lock, & v_3 peeling probe",
            args=(
                ArgSpec(("--max-d",), {"type": int, "default": 10, "help": "Max eliminated run-pairs d (default 10)"}),
                ArgSpec(("--max-bits",), {"type": int, "default": 16, "help": "Max bit-width B for v_3 top-band peeling (default 16)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_adelic_subspace_mitm,
        ),
        SubcommandSpec(
            name="peeling-subspace-backbone",
            help_text="Run Round-4 2-adic peeling Subspace non-degeneracy (#598), Case-2 collapse, full v_3 backbone, & small-q reflection probe",
            args=(
                ArgSpec(("--max-d",), {"type": int, "default": 12, "help": "Max eliminated run-pairs d (default 12)"}),
                ArgSpec(("--max-bits",), {"type": int, "default": 16, "help": "Max bit-width B for full-depth v_3 backbone (default 16)"}),
                ArgSpec(("--max-u",), {"type": int, "default": 60, "help": "Max odd run-length u for small-q reflection table (default 60)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_peeling_subspace_backbone,
        ),
    ),
    dest_attr="lab_command",
)


def register_lab_wu_workbench_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register `#594` reusable Wu-horizon workbench subcommands via `CliCommandRegistry`."""
    _WU_WORKBENCH_REGISTRY.register_all(lab_sub)


def dispatch_lab_wu_workbench_command(args: argparse.Namespace) -> bool:
    """Dispatch `#594` workbench subcommands in `O(1)` via `CliCommandRegistry`."""
    return _WU_WORKBENCH_REGISTRY.dispatch(args)


# APAF Bioinformatics | cli_lab_wu_workbench.py | Approved | 2026-12-19
