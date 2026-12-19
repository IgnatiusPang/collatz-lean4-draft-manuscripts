"""Wall 1 m-stratified cascade, Bhargava-Coppersmith LLL, and super-critical record-floor sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import Dict, Optional, Tuple

from .cascade_bhargava_supercrit_ops import (
    bhargava_coppersmith_lll_profile,
    exact_ballot_address_tree,
    iterated_block_cascade_profile,
    supercritical_shell_record_profile,
)
from .foil_gate import FoilCase, Hypothesis, build_mod3_augmented_26_foil_gate
from .grid2d import foil2_continuation_separation
from .models import Orbit, ShortcutMap, Verdict
from .sprint_framework import BarrierSprintProbe, Foil26BenchmarkRunner

_VALID_MODES = ("record_floor", "acyclic_pos_record")


@dataclass(frozen=True)
class SupercriticalRecordCascadeHypothesis(Hypothesis):
    """Super-critical `L >= 21B` target-shell hypothesis without hardcoding `c == 1`."""

    mode: str = "record_floor"

    @property
    def name(self) -> str:
        return f"SupercriticalRecordCascadeHypothesis[{self.mode}]"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if self.mode not in _VALID_MODES:
            raise ValueError(f"Unsupported mode: {self.mode}")
        if orbit.map.a != 3 or orbit.map.c <= 0 or not orbit.in_strict_ballot:
            return False
        eff_b = max(1, shell_b)
        if not ((1 << eff_b) <= orbit.x0 < (1 << (eff_b + 1))):
            return False
        if orbit.horizon < 21 * eff_b:
            return False
        if self.mode == "acyclic_pos_record":
            return len(set(orbit.states)) == len(orbit.states)
        return True

    def applies(self, orbit: Orbit) -> bool:
        shell_b = max(1, orbit.x0.bit_length() - 1) if orbit.x0 >= 2 else 1
        return self.applies_at_shell(orbit, shell_b)


@dataclass(frozen=True)
class CascadeBhargavaSupercritConfig:
    """Configuration for DE-0246 zero-Lean cascade/Bhargava/super-critical sprint."""

    max_bits: int = 16
    max_bhargava_l: int = 14
    max_exact_l: int = 21
    max_record_bits: int = 17
    max_foil_bits: int = 12
    seed: int = 42


def iterated_block_cascade_audit(
    max_bits: int = 16,
    foil_bit: int = 12,
) -> Dict[str, object]:
    """Audit Round-1 physical-atom transition and m-stratified multi-round block cascade."""
    return iterated_block_cascade_profile(
        max_bits=max_bits,
        theta_list=(0.50, 0.75),
        foil_bit=foil_bit,
    )


def bhargava_coppersmith_lll_audit(
    max_bhargava_l: int = 14,
    foil_bit: int = 10,
) -> Dict[str, object]:
    """Audit 2-adic Bhargava P-orderings, Howgrave-Graham LLL, and checkpoint relations."""
    return bhargava_coppersmith_lll_profile(
        max_bhargava_l=max_bhargava_l,
        max_deg=12,
        foil_bit=foil_bit,
    )


def supercritical_shell_record_audit(
    max_exact_l: int = 21,
    max_record_bits: int = 17,
) -> Dict[str, object]:
    """Audit exact super-critical `L<=21` shells, negative-pole law, and record-floor ladder."""
    return supercritical_shell_record_profile(
        max_exact_l=max_exact_l,
        max_record_bits=max_record_bits,
        record_l_cap=200,
    )


def _parity_bit_count(n_val: int) -> int:
    """Return popcount mod 2 without relying on Python 3.10 `int.bit_count()`."""
    return bin(n_val).count("1") & 1


def _build_synth_supercrit_foil3_case(shell_b: int, variant: int) -> FoilCase:
    """Construct a deterministic non-periodic super-critical `Foil 3` witness at `L = 21 * B`."""
    horizon = 21 * shell_b
    mod_l = 1 << horizon
    mask_l = mod_l - 1
    pow_2 = tuple(1 << t for t in range(horizon + 2))
    pow_3 = tuple(3 ** m for m in range(horizon + 2))

    def _step(acc: Tuple[int, int, int], t_idx: int) -> Tuple[int, int, int]:
        m_cur, c_cur, last_zero = acc
        can_zero = pow_3[m_cur] > pow_2[t_idx + 1]
        tm_bit = _parity_bit_count(t_idx + 7 * variant + 3)
        pert = ((t_idx * t_idx + 5 * variant + 1) >> 2) & 1
        want_zero = (t_idx >= 3) and ((tm_bit ^ pert) == 0) and (t_idx - last_zero >= 2)
        if can_zero and want_zero:
            return (m_cur, c_cur, t_idx)
        return (m_cur + 1, 3 * c_cur + pow_2[t_idx], last_zero)

    m_tot, c_tot, _ = reduce(_step, range(horizon), (0, 0, -10))
    z_val = (-pow(3, -m_tot, mod_l) * c_tot) & mask_l
    if z_val < (1 << (shell_b + 1)):
        # Guarantee above-shell address without breaking the final strict-ballot bit.
        m_tot, c_tot, _ = reduce(_step, range(horizon), (0, 0, -10))
        z_alt = (-pow(3, -m_tot, mod_l) * c_tot) & mask_l
        if z_alt < (1 << (shell_b + 1)) and pow_3[m_tot] > pow_2[horizon]:
            z_val = z_alt | (1 << (horizon - 1))
        else:
            z_val = z_alt
    return FoilCase(
        name=f"synth_nonper_foil3_B{shell_b}_v{variant}",
        foil_family="Foil3_SyntheticNonPeriodic",
        map=ShortcutMap(3, 1),
        x0=z_val,
        horizon=horizon,
        expected_survival=True,
        is_primitive=True,
        description=f"Synthetic non-periodic strict-ballot Foil 3 witness at B={shell_b}, L={horizon}",
        shell_B=shell_b,
    )


def _count_subcrit_survivors(
    hyp: SupercriticalRecordCascadeHypothesis,
    b_len: int,
    a_val: int,
    c_val: int,
    mults: Tuple[int, ...],
) -> Tuple[Tuple[int, ...], int]:
    """Count genuine `[2^B, 2^(B+1))` strict-ballot survivors via `Foil26BenchmarkRunner`."""
    return Foil26BenchmarkRunner.scan_nonperiodic_survivors(
        hyp=hyp,
        shell_bits=b_len,
        mults=mults,
        maps=((a_val, c_val),),
        use_explicit_shell=True,
    )[(a_val, c_val)]


def supercritical_cascade_foil26_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Screen `record_floor` and `acyclic_pos_record` on FoilGate-26, sub-critical, and synthetic Foil 3."""
    gate = build_mod3_augmented_26_foil_gate()
    hyp_rf = SupercriticalRecordCascadeHypothesis(mode="record_floor")
    hyp_ap = SupercriticalRecordCascadeHypothesis(mode="acyclic_pos_record")

    rep_rf = gate.screen(hyp_rf)
    rep_ap = gate.screen(hyp_ap)

    def _explicit_shell_screen(hyp: SupercriticalRecordCascadeHypothesis) -> Tuple[int, Tuple[str, ...]]:
        def _chk(case: FoilCase) -> Tuple[bool, str]:
            orb = case.build_orbit()
            shell_b = case.shell_B if case.shell_B is not None else max(1, case.x0.bit_length() - 1)
            forbids = hyp.applies_at_shell(orb, shell_b)
            ok = (not forbids) if case.expected_survival else forbids
            return (ok, case.name)

        res = tuple(map(_chk, gate.cases))
        killed = tuple(map(lambda r: r[1], filter(lambda r: not r[0], res)))
        return (len(killed), killed)

    rf_sh_killed, rf_sh_names = _explicit_shell_screen(hyp_rf)
    ap_sh_killed, ap_sh_names = _explicit_shell_screen(hyp_ap)

    # Verify synthetic non-periodic super-critical Foil 3 witnesses (B=3,4; 8 cases).
    synth_specs = ((3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3))
    synth_cases = tuple(map(lambda sv: _build_synth_supercrit_foil3_case(sv[0], sv[1]), synth_specs))

    def _check_synth(case: FoilCase) -> Tuple[int, int, int]:
        orb = case.build_orbit()
        b_s = case.shell_B if case.shell_B is not None else 3
        is_ballot = orb.ballot_depth >= case.horizon
        is_nonper = len(set(orb.states)) == len(orb.states)
        above_shell = case.x0 >= (1 << (b_s + 1))
        gen_bad = 0 if (is_ballot and is_nonper and above_shell) else 1
        rf_bad = 1 if hyp_rf.applies_at_shell(orb, b_s) else 0
        ap_bad = 1 if hyp_ap.applies_at_shell(orb, b_s) else 0
        return (gen_bad, rf_bad, ap_bad)

    synth_res = tuple(map(_check_synth, synth_cases))
    synth_foil3_viols = sum(map(lambda r: r[0] + r[1] + r[2], synth_res))

    # Verify sub-critical [2^B, 2^(B+1)) survivors across L = 2B, 4B, 6B, 8B trigger 0 false positives.
    mults = (2, 4, 6, 8)
    eff_b = max(6, min(12, max_foil_bits))
    np_rf_3p1, fp_rf_3p1 = _count_subcrit_survivors(hyp_rf, eff_b, 3, 1, mults)
    np_ap_3p1, fp_ap_3p1 = _count_subcrit_survivors(hyp_ap, eff_b, 3, 1, mults)
    np_3p5, fp_3p5 = _count_subcrit_survivors(hyp_ap, eff_b, 3, 5, mults)
    np_3p13, fp_3p13 = _count_subcrit_survivors(hyp_ap, eff_b, 3, 13, mults)
    subcrit_false_pos = fp_rf_3p1 + fp_ap_3p1 + fp_3p5 + fp_3p13

    # Exact identity sanity checks on Foil 1a/1b/1c/3 membership counts.
    foil_exact_viols = 0
    if len(gate.cases) != 26 or len(exact_ballot_address_tree(6, 3, 1)) != 8:
        foil_exact_viols = 1
    _, foil2_sep = foil2_continuation_separation()
    return {
        "foil_exact_viols": foil_exact_viols,
        "subcrit_false_pos": subcrit_false_pos,
        "synth_foil3_viols": synth_foil3_viols,
        "synth_foil3_count": len(synth_cases),
        "foil2_separated": foil2_sep,
        "rf_std_verdict": rep_rf.verdict.value,
        "rf_std_killed": len(rep_rf.killed_by),
        "rf_std_killed_by": rep_rf.killed_by,
        "rf_shell_killed": rf_sh_killed,
        "rf_shell_killed_by": rf_sh_names,
        "ap_std_verdict": rep_ap.verdict.value,
        "ap_std_killed": len(rep_ap.killed_by),
        "ap_std_killed_by": rep_ap.killed_by,
        "ap_shell_killed": ap_sh_killed,
        "ap_shell_killed_by": ap_sh_names,
        "subcrit_b": eff_b,
        "subcrit_mults": mults,
        "np_3p1_rf": np_rf_3p1,
        "np_3p1_ap": np_ap_3p1,
        "np_3p5": np_3p5,
        "np_3p13": np_3p13,
        "horizon_tautology": True,
        "tautology_note": "Pattern #8: acyclic_pos_record passes 26/26 only by restating `[2^B, 2^(B+1)) + L >= 21B + acyclic`.",
    }


class CascadeBhargavaSupercritProbe(BarrierSprintProbe):
    """Unified DE-0246 probe attacking the Wall 1 Core Takeaway via `BarrierSprintProbe`."""

    @property
    def name(self) -> str:
        return "cascade_bhargava_supercrit_probe"

    def default_config(self) -> CascadeBhargavaSupercritConfig:
        return CascadeBhargavaSupercritConfig()

    def run_audits(self, cfg: CascadeBhargavaSupercritConfig) -> Dict[str, object]:
        return {
            "audit1": iterated_block_cascade_audit(max_bits=cfg.max_bits, foil_bit=min(12, cfg.max_bits)),
            "audit2": bhargava_coppersmith_lll_audit(max_bhargava_l=cfg.max_bhargava_l, foil_bit=min(10, cfg.max_foil_bits)),
            "audit3": supercritical_shell_record_audit(max_exact_l=cfg.max_exact_l, max_record_bits=cfg.max_record_bits),
            "audit4": supercritical_cascade_foil26_audit(max_foil_bits=cfg.max_foil_bits),
        }

    def compute_exact_viols(self, audits: Dict[str, object]) -> int:
        a1, a2, a3, a4 = audits["audit1"], audits["audit2"], audits["audit3"], audits["audit4"]
        return int(
            a1["parseval_viols"] + a1["c_density_inv_viols"] + a1["strat_cs_viols"] + a1["atom_lb_viols"]
            + a2["bhargava_div_viols"] + a2["bhargava_f1a_iso_viols"] + a2["odd_legendre_viols"]
            + a2["coppersmith_diag_viols"] + a2["hg_lll_valid_viols"] + a2["rel_lll_eval_viols"]
            + a3["tree_gen_viols"] + a3["shell_sum_viols"] + a3["neg_pole_viols"]
            + a3["c_dict_viols"] + a3["record_mono_viols"]
            + a4["foil_exact_viols"] + a4["subcrit_false_pos"] + a4["synth_foil3_viols"]
        )

    def compute_foil2_separated(self, audits: Dict[str, object]) -> bool:
        return bool(audits["audit1"]["foil2_separated"] and audits["audit4"]["foil2_separated"])

    def resolve_verdict_and_mode(
        self,
        audits: Dict[str, object],
        exact_viols: int,
        foil2_separated: bool,
    ) -> Tuple[Verdict, str]:
        a2, a4 = audits["audit2"], audits["audit4"]
        barrier_hit = a2["min_hg_ratio"] >= 1.0 or a4["rf_shell_killed"] > 0 or bool(a4["horizon_tautology"])
        return (Verdict.KILLED if barrier_hit else Verdict.INCONCLUSIVE), "de0246_cascade_bhargava_supercrit_barrier"


__all__ = [
    "CascadeBhargavaSupercritConfig",
    "CascadeBhargavaSupercritProbe",
    "SupercriticalRecordCascadeHypothesis",
    "bhargava_coppersmith_lll_audit",
    "iterated_block_cascade_audit",
    "supercritical_cascade_foil26_audit",
    "supercritical_shell_record_audit",
]

# APAF Bioinformatics | cascade_bhargava_supercrit_sprint.py | Approved | 2026-12-19
