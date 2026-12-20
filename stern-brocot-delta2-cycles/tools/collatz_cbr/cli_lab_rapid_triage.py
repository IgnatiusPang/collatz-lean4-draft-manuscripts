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


_REGISTRY = CliCommandRegistry(
    specs=(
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
