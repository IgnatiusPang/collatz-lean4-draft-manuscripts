"""Carry-Ballot-Reciprocity (CBR) unified Python toolset for Collatz analysis."""

from . import wall1_lab as _wall1_lab
from .legacy_ballot_shell_probes import (
    BallotShellLegacySuite,
    probe_ballot_exit_pinch_and_shifted_even_defect,
    probe_divergence_upward_exit_frequent_shell,
    probe_glide_peak_excursion_and_backward_preimages,
    probe_three_adic_fiber_collapse_and_half_fib_basin,
)
from .legacy_fourier_bohr_probes import (
    FourierBohrLegacySuite,
    probe_backward_ifs_branching,
    probe_ballot_fourier_l1,
    probe_horizon_extension_near_critical_bohr,
    probe_korec_phase_transition_and_ghost_topological_density,
    probe_linear_horizon_disjointness,
    run_all_wall1_disjointness_probes,
    run_fourier_l1_probes,
)
from .carry import CarryFiltrationAnalyzer, extract_t2_local_rule, scan_carry_filtration, scan_carry_phase_diagram
from .core import (
    CarryRippleMap,
    OrbitTrace,
    VALID_MAPS,
    analyse_orbit,
    ballot_cone_depth,
    binary_entropy,
    carry_chain_length,
    carry_free_step,
    exact_carry,
    fast_prime_factors,
    foil_shortcut_step,
    foil_truncated_carry_step,
    forward_strict_ballot_words,
    iter_step,
    popcount,
    room0_depth,
    shortcut_step,
    signed_mod,
    trace_ballot_orbit,
    truncated_carry_step,
)
from .dual_reciprocity_probes import (
    DualReciprocityLegacySuite,
    probe_garner_terras_and_rational_ghost_shells,
    probe_subshell_capacity_and_foil_five,
    probe_transcendental_carry_floor_and_mirror_shells,
    probe_uncoupled_prefix_suffix_cushion_barrier,
    probe_zero_wrap_two_prime_reciprocity,
    run_dual_reciprocity_probes,
)
from .literature_probes import (
    LiteratureLegacySuite,
    circular_block_count,
    gowers_u2_from_real,
    gowers_u3_from_real,
    probe_carry_transfer_and_odd_r,
    probe_gowers_uniformity,
    probe_seam2b_block_arity,
    probe_toric_height_and_radical,
    run_all_literature_probes,
)
from .reciprocity import (
    ChristoffelReciprocityAnalyzer,
    analyse_seam2b_carry_coupling,
    analyse_sturmian_defect,
    analyse_witt_quotients,
    christoffel_word,
    cycle_sum_C,
    factorise_int,
    generate_ballot_words,
    metric_summary,
)
from .sign_asymmetric_probes import (
    SignAsymmetricLegacySuite,
    all_cyclic_sums,
    probe_a1_lsb_avalanche_and_carry_fuel,
    probe_a2_archimedean_overshoot_coupling,
    probe_b1_cyclic_minimum_polytope,
    probe_b2_2adic_positivity_and_crt_on_mplus,
    run_sign_asymmetric_probes,
)
from .stepping_stones_probes import (
    SteppingStonesLegacySuite,
    probe_unit1_polynomial_anf_degree,
    probe_unit2_supercritical_subhorizon_evacuation,
    probe_unit3_offset_dominance_and_growing_foils,
    run_all_stepping_stone_probes,
)
from .superlog_and_lattice_probes import (
    SuperlogLatticeLegacySuite,
    lll_reduce,
    probe_multiblock_checkpoint_decay,
    probe_superlog_horizon_extinction,
    probe_wall2_global_lattice,
    run_superlog_and_lattice_probes,
)
from .wall1_lab import *  # noqa: F401, F403
from .walsh import WalshSpectrumAnalyzer, compare_foil_walsh_and_carries, fwht, fwht_radix2, signed_walsh_spectrum


def run_unified_report(bits: int = 10, max_r: int = 6, S: int = 20, m: int = 12) -> dict:
    """Run all four CBR layers together and return a combined summary dictionary."""
    carry_res = scan_carry_filtration(bits=bits, max_r=max_r)
    walsh_t0 = signed_walsh_spectrum(bits=bits, steps=bits, r=0)
    walsh_inf = signed_walsh_spectrum(bits=bits, steps=bits, r=None)
    sturmian_res = analyse_sturmian_defect(S=S, m=m, max_defect=5, sample_limit=300)
    witt_res = analyse_witt_quotients(S=S, m=m, max_words=3000)
    return {
        "layer1_carry_filtration": carry_res,
        "layer3_walsh_t0": walsh_t0,
        "layer3_walsh_inf": walsh_inf,
        "layer4_sturmian": sturmian_res,
        "layer4_witt": witt_res,
    }


_LEGACY_EXPORTS = [
    "BallotShellLegacySuite",
    "CarryFiltrationAnalyzer",
    "CarryRippleMap",
    "ChristoffelReciprocityAnalyzer",
    "DualReciprocityLegacySuite",
    "FourierBohrLegacySuite",
    "LiteratureLegacySuite",
    "OrbitTrace",
    "SignAsymmetricLegacySuite",
    "SteppingStonesLegacySuite",
    "SuperlogLatticeLegacySuite",
    "VALID_MAPS",
    "WalshSpectrumAnalyzer",
    "all_cyclic_sums",
    "analyse_orbit",
    "analyse_seam2b_carry_coupling",
    "analyse_sturmian_defect",
    "analyse_witt_quotients",
    "ballot_cone_depth",
    "binary_entropy",
    "carry_chain_length",
    "carry_free_step",
    "christoffel_word",
    "circular_block_count",
    "compare_foil_walsh_and_carries",
    "cycle_sum_C",
    "exact_carry",
    "extract_t2_local_rule",
    "factorise_int",
    "fast_prime_factors",
    "foil_shortcut_step",
    "foil_truncated_carry_step",
    "forward_strict_ballot_words",
    "fwht",
    "fwht_radix2",
    "generate_ballot_words",
    "gowers_u2_from_real",
    "gowers_u3_from_real",
    "iter_step",
    "lll_reduce",
    "metric_summary",
    "popcount",
    "probe_a1_lsb_avalanche_and_carry_fuel",
    "probe_a2_archimedean_overshoot_coupling",
    "probe_b1_cyclic_minimum_polytope",
    "probe_b2_2adic_positivity_and_crt_on_mplus",
    "probe_backward_ifs_branching",
    "probe_ballot_exit_pinch_and_shifted_even_defect",
    "probe_ballot_fourier_l1",
    "probe_carry_transfer_and_odd_r",
    "probe_divergence_upward_exit_frequent_shell",
    "probe_garner_terras_and_rational_ghost_shells",
    "probe_glide_peak_excursion_and_backward_preimages",
    "probe_gowers_uniformity",
    "probe_horizon_extension_near_critical_bohr",
    "probe_korec_phase_transition_and_ghost_topological_density",
    "probe_linear_horizon_disjointness",
    "probe_multiblock_checkpoint_decay",
    "probe_seam2b_block_arity",
    "probe_subshell_capacity_and_foil_five",
    "probe_superlog_horizon_extinction",
    "probe_three_adic_fiber_collapse_and_half_fib_basin",
    "probe_toric_height_and_radical",
    "probe_transcendental_carry_floor_and_mirror_shells",
    "probe_uncoupled_prefix_suffix_cushion_barrier",
    "probe_unit1_polynomial_anf_degree",
    "probe_unit2_supercritical_subhorizon_evacuation",
    "probe_unit3_offset_dominance_and_growing_foils",
    "probe_wall2_global_lattice",
    "probe_zero_wrap_two_prime_reciprocity",
    "room0_depth",
    "run_all_literature_probes",
    "run_all_stepping_stone_probes",
    "run_all_wall1_disjointness_probes",
    "run_dual_reciprocity_probes",
    "run_fourier_l1_probes",
    "run_sign_asymmetric_probes",
    "run_superlog_and_lattice_probes",
    "run_unified_report",
    "scan_carry_filtration",
    "scan_carry_phase_diagram",
    "shortcut_step",
    "signed_mod",
    "signed_walsh_spectrum",
    "trace_ballot_orbit",
    "truncated_carry_step",
]

__all__ = sorted(set(_LEGACY_EXPORTS) | set(_wall1_lab.__all__))

# APAF Bioinformatics | __init__.py | Approved | 2026-12-19
