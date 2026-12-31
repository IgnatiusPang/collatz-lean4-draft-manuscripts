"""Declarative loop-free CLI handlers for Round-5+ Wu-horizon workbench subcommands."""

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
from .wall1_lab.actual_orbit_subspace_and_global_rigidity_probe import (
    ActualOrbitSubspaceRigidityAnalyzer,
)
from .wall1_lab.pascal_ray_greens_and_signed_mellin_probe import (
    PascalRayGreensSignedMellinAnalyzer,
)
from .wall1_lab.h2_glide_christoffel_biradix_probe import (
    H2GlideChristoffelBiRadixProbe,
)

_TABLE = AsciiTable()
_EMITTER = CliOutputEmitter()


def _print_orbit_subspace_rigidity(payload: Dict[str, object]) -> None:
    a1: Dict[str, object] = payload["audit1_orbit_unit_compression"]  # type: ignore[assignment]
    a2: Dict[str, object] = payload["audit2_krasikov_biradix_barrier"]  # type: ignore[assignment]
    a3: Dict[str, object] = payload["audit3_orbit_partition_cohomology"]  # type: ignore[assignment]
    a4: Dict[str, object] = payload["audit4_multi_valley_checkpoint_det"]  # type: ignore[assignment]
    print(
        f"=== Round-5 Actual-Orbit Subspace & Krasikov Barrier "
        f"(exact_viols={payload['exact_viols']}, any_regime_b_pass={payload['any_regime_b_pass']}) ==="
    )
    print(
        f"\n[Audit 1] Actual iterShortcut Run-Pair Extraction & r_i in {{1,2}} Compression "
        f"(viols={a1['exact_viols']}):"
    )
    print(
        _tbl(
            ("map", "L", "k", "r<=2", "n_comp", "n_unc", "h_min_c", "q_glob"),
            ("label", "L", "k", "r_le2_frac", "n_comp", "n_uncomp", "h_min_comp", "q_glob"),
            a1["rows"],  # type: ignore[arg-type]
        )
    )
    print(f"Screening: {a1['screening']}")
    print(f"\n[Audit 2] Bi-Radix Krasikov Supercritical Barrier (viols={a2['exact_viols']}):")
    print(
        _tbl(
            ("word", "S", "m", "u_max", "denom", "cop6", "geo_mean", "ok"),
            ("word", "S", "m", "u_max", "denom", "coprime6", "geo_mean", "ok"),
            a2["word_rows"],  # type: ignore[arg-type]
        )
    )
    print(
        _tbl(
            ("lambda", "first_S>1", "wt_at_S", "ok"),
            ("lambda", "first_S_gt_1", "cycle_wt_at_S", "ok"),
            a2["fugacity_rows"],  # type: ignore[arg-type]
        )
    )
    print(f"\n[Audit 3] Orbit-Partition Cohomology (viols={a3['exact_viols']}):")
    print(
        _tbl(
            ("map", "L", "dist", "M1/M0", "lap_rhs", "H(w|4,9)"),
            ("label", "L", "distinct", "m1_over_m0", "lap_rhs", "cond_H_4_9"),
            a3["rows"],  # type: ignore[arg-type]
        )
    )
    print(f"Screening: {a3['screening']}")
    print(f"\n[Audit 4] Multi-Valley Checkpoint QQ Rank & (v2, v3) Det (viols={a4['exact_viols']}):")
    print(
        _tbl(
            ("map", "n", "rk", "v2", "v3", "rnd_v2", "rnd_v3"),
            ("label", "n", "rk_qq", "det_v2", "det_v3", "rnd_v2", "rnd_v3"),
            a4["rows"],  # type: ignore[arg-type]
        )
    )
    print(f"Screening: {a4['screening']}")


def _handle_orbit_subspace_rigidity(ns: argparse.Namespace) -> None:
    payload = ActualOrbitSubspaceRigidityAnalyzer().run_all(
        max_j2=int(ns.max_j2),
        max_k3=int(ns.max_k3),
    )
    _EMITTER.emit(payload, bool(ns.json), _print_orbit_subspace_rigidity)


def _print_ray_greens_signed_mellin(payload: Dict[str, object]) -> None:
    a1: Dict[str, object] = payload["audit1_pascal_ray_greens"]  # type: ignore[assignment]
    a2: Dict[str, object] = payload["audit2_zero_wrap_weighted_mellin"]  # type: ignore[assignment]
    a3: Dict[str, object] = payload["audit3_three_adic_cumulant"]  # type: ignore[assignment]
    a4: Dict[str, object] = payload["audit4_multisplit_mitm_syzygy"]  # type: ignore[assignment]
    print(
        f"=== Round-6 Pascal Ray Green's & Weighted Mellin Barrier "
        f"(exact_viols={payload['exact_viols']}, "
        f"breaks_96693={payload['any_breaks_96693_ceiling']}, "
        f"any_regime_b_pass={payload['any_regime_b_pass']}) ==="
    )
    print(
        f"\n[Audit 1] Pascal Ray Green's Function & Mod-3 Anatomy "
        f"(viols={a1['exact_viols']}, g_err={a1['green_recon_max_err']:.2e}, "
        f"c_err={a1['conserv_max_err']:.2e}, def_v={a1['phase_defect_viols']}, "
        f"jen_v={a1['jensen_viols']}, sib_v={a1['sibling_mod3_viols']}):"
    )
    print(
        _tbl(
            ("a", "v", "B", "emp^2", "jensen_ub", "saddle", "cross_t"),
            ("a", "v", "B", "emp_abs_sq", "jensen_ub", "saddle_pred", "cross_t_ratio"),
            a1["ray_rows"],  # type: ignore[arg-type]
        )
    )
    print(
        _tbl(
            ("B", "k", "s_tot", "cs_tot", "s_3div", "cs_3div", "s_cop3", "cs_cop3", "ray64", "n_ray"),
            ("B", "k", "s_tot", "cs_tot", "s_3div", "cs_3div", "s_cop3", "cs_cop3", "ray_cs_top64", "n_rays"),
            a1["anatomy_rows"],  # type: ignore[arg-type]
        )
    )
    print(
        f"\n[Audit 2] Zero-Wrap Weighted Mellin Parseval & Bilinear Sub-Shell "
        f"(viols={a2['exact_viols']}, p_err={a2['parseval_max_err']:.2e}, "
        f"inv_v={a2['inv_succ_viols']}):"
    )
    print(
        _tbl(
            ("l", "k", "D", "zw", "cD(0)", "1/(D+1)", "lhs", "rhs"),
            ("l", "k", "D", "zw_ok", "cD0", "inv_D1", "lhs_norm", "rhs_norm"),
            a2["parseval_rows"],  # type: ignore[arg-type]
        )
    )
    print(
        _tbl(
            ("B", "k", "base_cs", "l1=l/2", "half_val", "l1=l_top", "<1"),
            ("B", "k", "base_cs", "half_l1", "half_val", "l1_top_val", "below_1"),
            a2["subshell_rows"],  # type: ignore[arg-type]
        )
    )
    print(
        f"\n[Audit 3] Run-Pair 3-Adic Cumulant & Lag-1 Carry Corr "
        f"(viols={a3['exact_viols']}, par_v={a3['parity_mod3_viols']}, ult_v={a3['v3_ultrametric_viols']}):"
    )
    print(
        _tbl(
            ("map", "k", "odd_r", "log3_729", "corr(u,r)", "corr(r,u')"),
            ("label", "k", "odd_r_frac", "log3_cum_mod729", "corr_u_r", "corr_r_unext"),
            a3["rows"],  # type: ignore[arg-type]
        )
    )
    print(f"Screening: {a3['screening']}")
    print(
        f"\n[Audit 4] Multi-Split MITM Syzygy & Sylvester Resultant "
        f"(viols={a4['exact_viols']}, lock_v={a4['mitm_lock_viols']}):"
    )
    print(
        _tbl(
            ("map", "cuts", "ok", "rk", "syz_v2", "syz_v3", "res_v2", "res_v3"),
            ("label", "m_cuts", "lock_ok", "syz_rk", "syz_v2", "syz_v3", "res_v2", "res_v3"),
            a4["rows"],  # type: ignore[arg-type]
        )
    )
    print(f"Screening: {a4['screening']}")


def _handle_ray_greens_signed_mellin(ns: argparse.Namespace) -> None:
    payload = PascalRayGreensSignedMellinAnalyzer().run_all(
        max_bits=int(ns.max_bits),
        max_slice_bits=int(ns.max_slice_bits),
    )
    _EMITTER.emit(payload, bool(ns.json), _print_ray_greens_signed_mellin)


def _print_h2_glide_christoffel_biradix(payload: Dict[str, object]) -> None:
    a1: Dict[str, object] = payload["audit1_h2_domination_and_witnesses"]  # type: ignore[assignment]
    a2: Dict[str, object] = payload["audit2_christoffel_supremum_vs_sb751"]  # type: ignore[assignment]
    a3: Dict[str, object] = payload["audit3_dual_steiner_christoffel_pincer"]  # type: ignore[assignment]
    print(
        f"=== SB #761 h_min=2 Glide-Epoch, Christoffel Supremum & Bi-Radix Lock "
        f"(exact_viols={payload['exact_viols']}, closed={payload['collatz_conjecture_closed']}) ==="
    )
    print(
        f"[Audit 1] words={a1['words_checked']}, dom_viols={a1['dom_viols']}, "
        f"decomp_viols={a1['decomp_viols']}, foil1a_ok={a1['foil1a_neg1_at_5']['ok']}"  # type: ignore[index]
    )
    print(
        f"[Audit 2] slices={a2['slices_checked']}, strict_beats_sb751={a2['strict_beats_sb751']}, "
        f"viols={a2['exact_viols']}"
    )
    print(
        f"[Audit 3] c1_slices={len(a3['c1_rows'])}, foil_ok={a3['foil_ok']}, "  # type: ignore[arg-type]
        f"midpoint_pairs={a3['midpoint_pairs_checked']}, midpoint_viols={a3['midpoint_viols']}"
    )


def _handle_h2_glide_christoffel_biradix(ns: argparse.Namespace) -> None:
    payload = H2GlideChristoffelBiRadixProbe().run_all(
        exhaust_bits=int(ns.exhaust_bits),
        max_s=int(ns.max_s),
        include_485=not bool(ns.skip_485),
    )
    _EMITTER.emit(payload, bool(ns.json), _print_h2_glide_christoffel_biradix)


_WU_WORKBENCH_B_REGISTRY = CliCommandRegistry(
    specs=(
        SubcommandSpec(
            name="orbit-subspace-rigidity",
            help_text="Run Round-5 actual-orbit run-pair extraction (#599), unit compression, bi-radix Krasikov barrier, cohomology, & checkpoint det probe",
            args=(
                ArgSpec(("--max-j2",), {"type": int, "default": 8, "help": "Max 2-adic exponent J for Z/2^J Z check (default 8)"}),
                ArgSpec(("--max-k3",), {"type": int, "default": 6, "help": "Max 3-adic exponent K for Z/3^K Z check (default 6)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_orbit_subspace_rigidity,
        ),
        SubcommandSpec(
            name="ray-greens-signed-mellin",
            help_text="Run Round-6 Pascal ray Green's function (#600), mod-3 sibling diff, zero-wrap weighted Mellin Parseval, 3-adic cumulant, & multi-split MITM syzygy probe",
            args=(
                ArgSpec(("--max-bits",), {"type": int, "default": 14, "help": "Max bit-depth B for ray Green's & sub-shell audits (default 14)"}),
                ArgSpec(("--max-slice-bits",), {"type": int, "default": 10, "help": "Max bit-depth for single-Hamming-slice ray check (default 10)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_ray_greens_signed_mellin,
        ),
        SubcommandSpec(
            name="h2-glide-christoffel-biradix",
            help_text="Run SB #761 h_min=2 (110)^M glide-epoch domination, exact Christoffel carry supremum, and dual Steiner-Christoffel midpoint bi-radix probe",
            args=(
                ArgSpec(("--exhaust-bits",), {"type": int, "default": 11, "help": "Exhaustive word length for domination and epoch decomposition (default 11)"}),
                ArgSpec(("--max-s",), {"type": int, "default": 12, "help": "Max word length S for exact Christoffel carry supremum vs SB #751 (default 12)"}),
                ArgSpec(("--skip-485",), {"action": "store_true", "help": "Skip extended (149,94), (317,200), (485,306) pincer slices"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_h2_glide_christoffel_biradix,
        ),
    ),
    dest_attr="lab_command",
)


def register_lab_wu_workbench_b_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register Round-5+ Wu-horizon workbench subcommands via `CliCommandRegistry`."""
    _WU_WORKBENCH_B_REGISTRY.register_all(lab_sub)


def dispatch_lab_wu_workbench_b_command(args: argparse.Namespace) -> bool:
    """Dispatch Round-5+ workbench subcommands in `O(1)` via `CliCommandRegistry`."""
    return _WU_WORKBENCH_B_REGISTRY.dispatch(args)


# APAF Bioinformatics | cli_lab_wu_workbench_b.py | Approved | 2026-12-19
