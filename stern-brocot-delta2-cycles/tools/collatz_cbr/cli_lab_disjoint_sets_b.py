"""Overflow CLI router for disjoint-set / `#648`+ cyclic log-product lab subcommands.

Strictly zero-loop, Python 3.9.6-safe companion to `cli_lab_disjoint_sets.py` (799 lines).
"""

from __future__ import annotations

import argparse

from .cli_framework import ArgSpec, CliCommandRegistry, CliOutputEmitter, SubcommandSpec
from .wall1_lab import (
    AllAlphaCoifmanFeffermanModel,
    BellmanRadiusLadderConfig, BellmanRadiusLadderEngine,
    BlockTypeCarryConvolutionModel,
    ConductorFourierCocycleModel,
    ConvolutionConductorConfig, ConvolutionConductorEngine,
    CyclicKLHochmanConfig, CyclicKLHochmanEngine,
    EntryBandCoveringSymbolicModel,
    FourRegimeVerifier,
    KahanePeyriereRigidityConfig, KahanePeyriereRigidityEngine,
    KestenSelfSimilarIFSModel,
    LinearKirchhoffFloorConfig, LinearKirchhoffFloorEngine,
    OdometerPullbackSymbolicModel,
    RamBudgetSpec,
    Rank1OdometerElevationModel,
    StrictnessDefectSymbolicModel,
    StrictSubadditivityDefectConfig, StrictSubadditivityDefectEngine,
    SubexpMinBridgeSymbolicModel,
    TropicalDoubleShiftSymbolicModel,
    TwoMapEigenmeasureConfig, TwoMapEigenmeasureEngine,
    WordCycleEnergyConfig, WordCycleEnergyEngine,
)

_EMITTER = CliOutputEmitter()
_JSON_ARG = ArgSpec(("--json",), {"action": "store_true"})


def _std_args(p3_b: int, p5_b: int, b_it: int, p_it: int) -> tuple:
    return (
        ArgSpec(("--p3-max-b",), {"type": int, "default": p3_b}),
        ArgSpec(("--p5-max-b",), {"type": int, "default": p5_b}),
        ArgSpec(("--bellman-iters",), {"type": int, "default": b_it}),
        ArgSpec(("--primal-iters",), {"type": int, "default": p_it}),
        _JSON_ARG,
    )


def _handle_cyclic_kl_hochman(args: argparse.Namespace) -> None:
    cfg = CyclicKLHochmanConfig(p3_max_b=int(args.p3_max_b), p5_max_b=int(args.p5_max_b), iters=int(args.iters))
    _EMITTER.emit(CyclicKLHochmanEngine().run_full_audit(cfg), bool(args.json), lambda p: print(f"verdict={p.get('verdict')} critical_slopes_625={p.get('critical_slopes_625')}"))


def _handle_two_map_eigenmeasure(args: argparse.Namespace) -> None:
    cfg = TwoMapEigenmeasureConfig(p3_max_b=int(args.p3_max_b), p5_max_b=int(args.p5_max_b), p11_max_b=int(args.p11_max_b), bellman_iters=int(args.bellman_iters), primal_iters=int(args.primal_iters))
    _EMITTER.emit(TwoMapEigenmeasureEngine().run_full_audit(cfg), bool(args.json), lambda p: print(f"verdict={p.get('verdict')} max_eq_err_all={p.get('max_eq_err_all')} max_cyc_slack_all={p.get('max_cyc_slack_all')}"))


def _handle_kp_rigidity(args: argparse.Namespace) -> None:
    cfg = KahanePeyriereRigidityConfig(p3_max_b=int(args.p3_max_b), p5_max_b=int(args.p5_max_b), bellman_iters=int(args.bellman_iters), primal_iters=int(args.primal_iters))
    _EMITTER.emit(KahanePeyriereRigidityEngine().run_full_audit(cfg), bool(args.json), lambda p: print(f"verdict={p.get('verdict')} max_kl_js_err_all={p.get('max_kl_js_err_all')} d1_p3_cover4_contracts={p.get('d1_p3_cover4_contracts')}"))


def _handle_convolution_conductor(args: argparse.Namespace) -> None:
    cfg = ConvolutionConductorConfig(p3_max_b=int(args.p3_max_b), p5_max_b=int(args.p5_max_b), bellman_iters=int(args.bellman_iters), primal_iters=int(args.primal_iters))
    _EMITTER.emit(ConvolutionConductorEngine().run_full_audit(cfg), bool(args.json), lambda p: print(f"verdict={p.get('verdict')} max_conv_err_all={p.get('max_conv_err_all')} d2a_sobolev_contracts={p.get('d2a_sobolev_contracts')} d2b_uniform_sign_separates={p.get('d2b_uniform_sign_separates')}"))


def _handle_word_cycle_energy(args: argparse.Namespace) -> None:
    cfg = WordCycleEnergyConfig(p3_max_b=int(args.p3_max_b), p5_max_b=int(args.p5_max_b), bellman_iters=int(args.bellman_iters), primal_iters=int(args.primal_iters))
    _EMITTER.emit(WordCycleEnergyEngine().run_full_audit(cfg), bool(args.json), lambda p: print(f"verdict={p.get('verdict')} max_pt_err_all={p.get('max_pt_err_all')} d3a_monotone_in_b={p.get('d3a_monotone_in_b')} d3b_haar_word_cap_holds={p.get('d3b_haar_word_cap_holds')}"))


def _handle_linear_kirchhoff_floor(args: argparse.Namespace) -> None:
    alphas = tuple(map(lambda s: float(s.strip()), str(args.alphas).split(",")))
    cfg = LinearKirchhoffFloorConfig(p3_max_m=int(args.p3_max_m), p5_max_m=int(args.p5_max_m), alphas=alphas, j_max=int(args.j_max))
    _EMITTER.emit(LinearKirchhoffFloorEngine().run_full_audit(cfg), bool(args.json), lambda p: print(f"verdict={p.get('verdict')} l0_ok={p.get('l0_oracle', {}).get('l0_ok')} p3_anti={p.get('l1_alpha_grid', {}).get('alpha_antitone_top_two_M_p3')}"))


def _handle_bellman_radius_ladder(args: argparse.Namespace) -> None:
    p3_max, p5_max = int(args.p3_max_b), int(args.p5_max_b)
    p3_bs = tuple(range(4, max(5, p3_max + 1))) if p3_max >= 4 else (p3_max,)
    p5_bs = tuple(range(2, max(3, p5_max + 1))) if p5_max >= 2 else (p5_max,)
    sc = ((3, min(6, p3_max)), (3, min(8, p3_max)), (5, min(3, p5_max)), (5, min(4, p5_max)))
    sp = ((0.9, 1.0), (0.95, 1.0), (0.8, 0.9)) if bool(args.strictness) else ()
    cfg = BellmanRadiusLadderConfig(p3_bs=p3_bs, p5_bs=p5_bs, iters=int(args.iters), scaling_cases=sc, strictness_pairs=sp, strictness_p3_bs=p3_bs if sp else (), strictness_p5_bs=p5_bs if sp else ())
    _EMITTER.emit(BellmanRadiusLadderEngine().run_full_audit(cfg), bool(args.json), lambda p: print(f"verdict={p.get('verdict')} power_ok={p.get('b3_power_scaling', {}).get('power_scaling_ok')} b4_ok={p.get('b4_pointwise_lemma', {}).get('pointwise_power_lemma_ok')}"))


def _handle_strict_subadditivity_defect(args: argparse.Namespace) -> None:
    cfg = StrictSubadditivityDefectConfig(p3_max_m=int(args.p3_max_m), p5_max_m=int(args.p5_max_m), n4_p3_max_m=int(args.n4_p3_max_m), n4_p5_max_m=int(args.n4_p5_max_m), p5_iters=int(args.p5_iters), run_eigenmeasure=bool(args.eigenmeasure))
    _EMITTER.emit(StrictSubadditivityDefectEngine().run_full_audit(cfg), bool(args.json), lambda p: print(f"verdict={p.get('verdict')} max_rec_err={p.get('recurrence_max_err')} foil2_sep={p.get('foil2_sign_flip_ok')}"))


def _handle_padic_symbolic_preflight(args: argparse.Namespace) -> None:
    budget = RamBudgetSpec(max_ram_mb=float(args.max_ram_mb))
    verifier = FourRegimeVerifier(default_ram_budget=budget)
    models = (
        OdometerPullbackSymbolicModel(),
        KestenSelfSimilarIFSModel(),
        StrictnessDefectSymbolicModel(),
        Rank1OdometerElevationModel(),
        AllAlphaCoifmanFeffermanModel(),
        TropicalDoubleShiftSymbolicModel(),
        ConductorFourierCocycleModel(),
        SubexpMinBridgeSymbolicModel(),
        BlockTypeCarryConvolutionModel(),
        EntryBandCoveringSymbolicModel(),
    )
    payload = verifier.verify_symbolic_preflight_suite(
        models,
        p3_level=int(args.p3_level),
        p5_level=int(args.p5_level),
        ram_budget=budget,
    )
    _EMITTER.emit(
        payload,
        bool(args.json),
        lambda p: print(
            f"suite_passed={p.get('suite_passed')} model_count={p.get('model_count')} "
            f"has_sympy={p.get('has_sympy')} elapsed_s={p.get('elapsed_s')} "
            f"closed={p.get('collatz_conjecture_closed')}"
        ),
    )


def _handle_blocktype_carry_probe(args: argparse.Namespace) -> None:
    p3_bs = tuple(map(lambda s: int(s.strip()), str(args.p3_b_list).split(",")))
    p5_bs = tuple(map(lambda s: int(s.strip()), str(args.p5_b_list).split(",")))
    payload = BlockTypeCarryConvolutionModel().run_scale_sweep(
        p3_b_list=p3_bs,
        p5_b_list=p5_bs,
        carry_d=int(args.carry_d),
        max_ram_mb=float(args.max_ram_mb),
    )
    _EMITTER.emit(
        payload,
        bool(args.json),
        lambda p: print(
            f"model={p.get('model_name')} carry_d={p.get('carry_d')} "
            f"max_parity_err={p.get('max_parity_err')} "
            f"separated={p.get('unfrozen_vs_frozen_separated')} "
            f"elapsed_s={p.get('elapsed_s')} closed={p.get('collatz_conjecture_closed')}"
        ),
    )


_REGISTRY = CliCommandRegistry(
    specs=(
        SubcommandSpec(name="disjoint-cyclic-kl-hochman", help_text="Run #648 exact level-2 cylinder, div2-closed support, cyclic log-product oracle & certified primal diagnostics", args=(ArgSpec(("--p3-max-b",), {"type": int, "default": 6}), ArgSpec(("--p5-max-b",), {"type": int, "default": 4}), ArgSpec(("--iters",), {"type": int, "default": 200}), _JSON_ARG), handler=_handle_cyclic_kl_hochman),
        SubcommandSpec(name="disjoint-two-map-eigenmeasure", help_text="Run #649 zero-slack Bellman eigenmeasure, sub-unit L^q prime dichotomy, Hensel lift & p=3 Haar separation", args=(ArgSpec(("--p3-max-b",), {"type": int, "default": 8}), ArgSpec(("--p5-max-b",), {"type": int, "default": 5}), ArgSpec(("--p11-max-b",), {"type": int, "default": 2}), ArgSpec(("--bellman-iters",), {"type": int, "default": 320}), ArgSpec(("--primal-iters",), {"type": int, "default": 1800}), _JSON_ARG), handler=_handle_two_map_eigenmeasure),
        SubcommandSpec(name="disjoint-kahane-peyriere-rigidity", help_text="Run #650 Kahane-Peyriere curve, above-s_* freezing, KL/JS conservation & Haar rigidity, plus D1 probe", args=_std_args(7, 5, 300, 1500), handler=_handle_kp_rigidity),
        SubcommandSpec(name="disjoint-convolution-conductor-rigidity", help_text="Run #651 multiplicative convolution, Young bounds, Dirichlet envelope, conductor-shift nilpotency & probes D2a/D2b", args=_std_args(8, 4, 320, 1800), handler=_handle_convolution_conductor),
        SubcommandSpec(name="disjoint-word-cycle-energy-divergence", help_text="Run #652 word-adjoint conservation, p-adic cycle decay, Kakutani suppression, Plancherel/KL/L^q divergence & D3a/D3b", args=_std_args(8, 4, 320, 1800), handler=_handle_word_cycle_energy),
        SubcommandSpec(name="disjoint-linear-kirchhoff-floor", help_text="Run Track 1 linear-Kirchhoff / normalizedSyracuseDensity floor oracle (L0-L3)", args=(ArgSpec(("--p3-max-m",), {"type": int, "default": 13}), ArgSpec(("--p5-max-m",), {"type": int, "default": 7}), ArgSpec(("--alphas",), {"type": str, "default": "0.80,0.85,0.90,0.95,1.0"}), ArgSpec(("--j-max",), {"type": int, "default": 96}), _JSON_ARG), handler=_handle_linear_kirchhoff_floor),
        SubcommandSpec(name="disjoint-bellman-radius-ladder", help_text="Run Track 3 Bellman radius ladder & #653 power-scaling probes (B1-B5, optional N2 strictness)", args=(ArgSpec(("--p3-max-b",), {"type": int, "default": 10}), ArgSpec(("--p5-max-b",), {"type": int, "default": 6}), ArgSpec(("--iters",), {"type": int, "default": 700}), ArgSpec(("--strictness",), {"action": "store_true"}), _JSON_ARG), handler=_handle_bellman_radius_ladder),
        SubcommandSpec(name="disjoint-strict-subadditivity-defect", help_text="Run #654 exact two-map subadditivity defect oracle, two-root KP bracketing, N4 telescoping & E1-E3", args=(ArgSpec(("--p3-max-m",), {"type": int, "default": 9}), ArgSpec(("--p5-max-m",), {"type": int, "default": 5}), ArgSpec(("--n4-p3-max-m",), {"type": int, "default": 10}), ArgSpec(("--n4-p5-max-m",), {"type": int, "default": 6}), ArgSpec(("--p5-iters",), {"type": int, "default": 700}), ArgSpec(("--eigenmeasure",), {"action": "store_true"}), _JSON_ARG), handler=_handle_strict_subadditivity_defect),
        SubcommandSpec(name="disjoint-padic-symbolic-preflight", help_text="Run symbolic-first four-regime preflight across all 10 p-adic transfer models", args=(ArgSpec(("--p3-level",), {"type": int, "default": 4}), ArgSpec(("--p5-level",), {"type": int, "default": 3}), ArgSpec(("--max-ram-mb",), {"type": float, "default": 1024.0}), _JSON_ARG), handler=_handle_padic_symbolic_preflight),
        SubcommandSpec(name="disjoint-blocktype-carry-probe", help_text="Run Family-148-inspired scalar block-type & (b -> d) additive carry-convolution probe", args=(ArgSpec(("--p3-b-list",), {"type": str, "default": "5,6,7,8"}), ArgSpec(("--p5-b-list",), {"type": str, "default": "4,5"}), ArgSpec(("--carry-d",), {"type": int, "default": 2}), ArgSpec(("--max-ram-mb",), {"type": float, "default": 512.0}), _JSON_ARG), handler=_handle_blocktype_carry_probe),
    ),
    dest_attr="lab_command",
)


def register_lab_disjoint_set_b_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register overflow disjoint-set `lab` subcommands under `cbr.py lab`."""
    _REGISTRY.register_all(lab_sub)


def dispatch_lab_disjoint_set_b_command(args: argparse.Namespace) -> bool:
    """Dispatch overflow disjoint-set `lab` subcommands, returning True if handled."""
    return _REGISTRY.dispatch(args)


__all__ = ["dispatch_lab_disjoint_set_b_command", "register_lab_disjoint_set_b_subcommands"]

# APAF Bioinformatics | cli_lab_disjoint_sets_b.py | Approved | 2026-12-25
