"""Carry-Ballot-Reciprocity (CBR) unified Python toolset for Collatz analysis."""

from .carry import extract_t2_local_rule, scan_carry_filtration, scan_carry_phase_diagram
from .core import (
    VALID_MAPS,
    analyse_orbit,
    ballot_cone_depth,
    carry_chain_length,
    carry_free_step,
    exact_carry,
    foil_shortcut_step,
    foil_truncated_carry_step,
    iter_step,
    popcount,
    room0_depth,
    shortcut_step,
    truncated_carry_step,
)
from .reciprocity import (
    analyse_seam2b_carry_coupling,
    analyse_sturmian_defect,
    analyse_witt_quotients,
    christoffel_word,
    cycle_sum_C,
    factorise_int,
)
from .walsh import compare_foil_walsh_and_carries, fwht, signed_walsh_spectrum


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


__all__ = [
    "VALID_MAPS",
    "analyse_orbit",
    "analyse_seam2b_carry_coupling",
    "analyse_sturmian_defect",
    "analyse_witt_quotients",
    "ballot_cone_depth",
    "carry_chain_length",
    "carry_free_step",
    "christoffel_word",
    "compare_foil_walsh_and_carries",
    "cycle_sum_C",
    "exact_carry",
    "extract_t2_local_rule",
    "factorise_int",
    "foil_shortcut_step",
    "foil_truncated_carry_step",
    "fwht",
    "iter_step",
    "popcount",
    "room0_depth",
    "run_unified_report",
    "scan_carry_filtration",
    "scan_carry_phase_diagram",
    "shortcut_step",
    "signed_walsh_spectrum",
    "truncated_carry_step",
]
