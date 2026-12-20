#!/usr/bin/env python3
"""
Loop-free pre-flight gate, post-#598 baby-problem baseline calculator, and exact-zero vs.
null-baseline comparator for Collatz barrier-breaking mathematical mechanisms.
"""
from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
from functools import reduce
import json
import math
import pathlib
import random
import sys
from typing import Dict, Optional, Sequence, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
TOOLS_DIR = REPO_ROOT / "stern-brocot-delta2-cycles" / "tools"


@dataclass(frozen=True)
class BabyProblemSpec:
    """Quantitative definition and baseline threshold for a canonical post-#598 +epsilon baby problem."""

    code: str
    title: str
    baseline_ref: str
    baseline_metric: str
    baseline_value: float
    unsigned_ceiling: Optional[float]
    target_direction: str
    residual_trap_to_clear: str
    structural_handle: str

    def to_dict(self) -> Dict[str, object]:
        return {
            "code": self.code,
            "title": self.title,
            "baseline_ref": self.baseline_ref,
            "baseline_metric": self.baseline_metric,
            "baseline_value": self.baseline_value,
            "unsigned_ceiling": self.unsigned_ceiling,
            "target_direction": self.target_direction,
            "residual_trap_to_clear": self.residual_trap_to_clear,
            "structural_handle": self.structural_handle,
        }


def _binary_entropy(p_val: float) -> float:
    """Exact binary Shannon entropy H_2(p) in bits."""
    if p_val <= 0.0 or p_val >= 1.0:
        return 0.0
    q_val = 1.0 - p_val
    return -(p_val * math.log2(p_val) + q_val * math.log2(q_val))


def _solve_alpha_single_slice_l4_stdlib(
    delta: float,
    p0: float,
    use_g4: bool = True,
    grid: int = 2000,
) -> float:
    """Loop-free stdlib solver matching #595 single-slice L^4 Mellin clearance alpha_H(delta)."""
    h2_p0 = _binary_entropy(p0)

    def _max_lhs(alpha: float) -> float:
        def _eval_idx(i_val: int) -> float:
            s_val = float(i_val) / float(grid)
            t_val = (p0 - alpha * s_val) / (1.0 - alpha) if alpha < 1.0 else p0
            if not (0.0 < t_val < 1.0):
                return -1e9
            g4_val = math.log2(1.0 + ((2.0 * s_val - 1.0) ** 4)) if use_g4 else 0.0
            return (
                (1.0 - alpha) * _binary_entropy(t_val)
                + 2.0 * alpha * _binary_entropy(s_val)
                + 0.5 * alpha * g4_val
                + 0.5 * delta
            )

        return max(map(_eval_idx, range(1, grid)))

    def _bisect(bounds: Tuple[float, float], _step: int) -> Tuple[float, float]:
        lo_v, hi_v = bounds
        mid = 0.5 * (lo_v + hi_v)
        return (mid, hi_v) if _max_lhs(mid) < (2.0 * h2_p0) else (lo_v, mid)

    lo_fin, _ = reduce(_bisect, range(45), (0.85, 0.99999))
    return lo_fin


def mellin_post595_baselines(delta: float = 0.06) -> Tuple[float, float, float, float]:
    """Return (#593 alpha_V, #595 alpha_mu_L4, #595 alpha_slice_L4, unsigned g4=0 CS ceiling)."""
    p0 = math.log(2.0) / math.log(3.0)
    q0 = 1.0 - p0
    rho = (p0 * p0) + (q0 * q0)
    log2_rho = math.log2(rho)
    log2_c4 = math.log2(1.0 + ((2.0 * p0 - 1.0) ** 4))

    saddle_base = (math.sqrt(p0) + math.sqrt(q0)) ** 2
    alpha_593_v = 1.0 - delta / (1.0 - 0.5 * math.log2(2.0 / saddle_base))
    if TOOLS_DIR.exists():
        if str(TOOLS_DIR) not in sys.path:
            sys.path.insert(0, str(TOOLS_DIR))
        try:
            from collatz_cbr.wall1_lab.fourier_2adic import mellin_alpha_crit  # type: ignore

            alpha_593_v = float(mellin_alpha_crit(delta)[1])
        except Exception:
            pass

    alpha_595_mu = (-log2_rho - 0.5 * delta) / (-log2_rho + 0.5 * log2_c4)
    alpha_595_h = _solve_alpha_single_slice_l4_stdlib(delta, p0=p0, use_g4=True)
    ceil_h_g4_0 = _solve_alpha_single_slice_l4_stdlib(delta, p0=p0, use_g4=False)
    return (
        round(alpha_593_v, 5),
        round(alpha_595_mu, 5),
        round(alpha_595_h, 5),
        round(ceil_h_g4_0, 5),
    )


def canonical_baby_problems(delta: float = 0.06) -> Tuple[BabyProblemSpec, ...]:
    """Return the three updated post-#598 canonical +epsilon baby problems."""
    a593_v, a595_mu, a595_h, ceil_h = mellin_post595_baselines(delta)
    return (
        BabyProblemSpec(
            code="A",
            title="Regime-B Short-Run Ordered {2, 3}-Unit Exclusion Past h_min = 2",
            baseline_ref="Lean #596-#598 (k(L)/log L -> inf via 2-adic peeling + Schlickewei) & DE-0247/DE-0254",
            baseline_metric="max_cleared_linear_zero_run_fraction_eps_at_h_min_eq_2",
            baseline_value=0.0,
            unsigned_ceiling=None,
            target_direction=(
                "fractional_power_k_le_L^eta (eta in (0,1)) or linear_eps > 0 (towards Regime-B 0.2407) "
                "on aperiodic C_L^{aper} without requiring h_min > 2"
            ),
            residual_trap_to_clear=(
                "DE-0254 Case-2 adjacent collapse hits h_min = 2 on champions 27..35655 (u_j <= 8, r_j <= 6)"
            ),
            structural_handle=(
                "Collective carry locking across chains of h_min = 2 blocks, #596 reciprocal even-state "
                "log budget, and #597 Pillar 4 aperiodic disjoint-image & level-crossing conservation"
            ),
        ),
        BabyProblemSpec(
            code="B",
            title=f"Signed Off-Backbone Halo Cancellation Past Unsigned CS Ceiling (delta = {delta:.2f})",
            baseline_ref=(
                f"Lean #595 (alpha_H = {a595_h:.5f}, alpha_mu = {a595_mu:.5f}; up from #593 {a593_v:.5f}) "
                "& DE-0251/DE-0254"
            ),
            baseline_metric=f"cleared_conductor_fraction_alpha_H (90.92% of unsigned g4=0 CS ceiling {ceil_h:.5f} exhausted)",
            baseline_value=a595_h,
            unsigned_ceiling=ceil_h,
            target_direction=(
                f"strictly_greater_than_unsigned_CS_ceiling_{ceil_h:.5f} (via signed top-3.63% pairing)"
            ),
            residual_trap_to_clear=(
                "DE-0251/DE-0254 composite off-backbone spikes r == +-a * 3^v (mod 2^B) (odd a >= 5, cs_off = 9.583) "
                "& Foil 1a uncoupled Im(mu_B) kill"
            ),
            structural_handle=(
                "Signed bilinear cancellation across composite family r == +-a * 3^v (mod 2^B) coupling "
                "Postnikov 2-adic phase of C_k(chi) with shifted +1 target-window phase e(r x_0 / 2^B)"
            ),
        ),
        BabyProblemSpec(
            code="C",
            title="Multi-Split Past-3-Adic / Future-2-Adic MITM & Growing-Degree Bi-Radix Rigidity",
            baseline_ref="Lean #597 Pillar 3 (r_3 = x_t = r_2 interior lock) & DE-0250/DE-0252/DE-0253",
            baseline_metric="multi_split_or_growing_degree_deficit_vs_matched_random_odd_control",
            baseline_value=0.0,
            unsigned_ceiling=None,
            target_direction=(
                "monotone_positive_deficit_across_3_scales_with_WuScreeningHarness_champ_fp_eq_0"
            ),
            residual_trap_to_clear=(
                "DE-0250..DE-0253 full rank of s = 2, 3 Hasse/CZ jets, degree-2, 3 Hermite-Pade kernels, "
                "root-of-unity Mahler values, and single-split raw MITM singular values"
            ),
            structural_handle=(
                "Simultaneous m >= 3 interior split locks r_3(w_{<=t_j}) = r_2(w_{>t_j}) or growing-degree "
                "s(L) -> inf bi-radix elimination inside #594 tube 2^t(y_t + 1) < (1/3) 3^(m_t) B(t + 3)"
            ),
        ),
    )


def _exact_ballot_residues_fallback(l_val: int) -> Tuple[int, ...]:
    """Fallback loop-free strict-ballot residue builder if wall1_lab is not on sys.path."""
    pow_2 = tuple(map(lambda t: 1 << t, range(l_val + 2)))
    pow_3 = tuple(map(lambda m: 3 ** m, range(l_val + 2)))
    mod_l = 1 << l_val
    mask_l = mod_l - 1

    def _expand_step(nodes: Tuple[Tuple[int, int], ...], t_idx: int) -> Tuple[Tuple[int, int], ...]:
        def _branch(mc: Tuple[int, int]) -> Tuple[Tuple[int, int], ...]:
            m_cur, c_cur = mc
            one_node = (m_cur + 1, 3 * c_cur + pow_2[t_idx])
            out_one = (one_node,) if pow_3[m_cur + 1] > pow_2[t_idx + 1] else ()
            out_zero = ((m_cur, c_cur),) if pow_3[m_cur] > pow_2[t_idx + 1] else ()
            return out_zero + out_one

        return reduce(lambda acc, item: acc + item, map(_branch, nodes), ())

    final_nodes = reduce(_expand_step, range(l_val), ((0, 0),))
    return tuple(map(lambda mc: (-pow(3, -mc[0], mod_l) * mc[1]) & mask_l, final_nodes))


def load_z_plus_one(l_val: int) -> Tuple[int, ...]:
    """Load exact Z_L^(+1) strict-ballot odd residues modulo 2^L."""
    if TOOLS_DIR.exists():
        if str(TOOLS_DIR) not in sys.path:
            sys.path.insert(0, str(TOOLS_DIR))
        try:
            from collatz_cbr.wall1_lab.cascade_bhargava_supercrit_ops import (  # type: ignore
                exact_ballot_address_tree,
            )

            tree = exact_ballot_address_tree(l_val, 3, 1)
            return tuple(map(lambda node: int(node[0]), tree))
        except Exception:
            pass
    return _exact_ballot_residues_fallback(l_val)


def exact_zero_vs_null_scan(l_val: int = 12, seed: int = 42) -> Dict[str, object]:
    """Compare Z_L^(+1) exact invariants against reflected 0^- and matched-cardinality random odd sets."""
    eff_l = max(4, min(20, int(l_val)))
    mod_l = 1 << eff_l
    z_pos = tuple(sorted(load_z_plus_one(eff_l)))
    z_neg = tuple(sorted(map(lambda z_v: mod_l - z_v, z_pos)))
    n_card = len(z_pos)

    rng = random.Random(seed)
    all_odds = tuple(range(1, mod_l, 2))
    rand_ctrl = tuple(sorted(rng.sample(all_odds, n_card)))

    def _profile(arr: Sequence[int]) -> Dict[str, object]:
        mod4_set = tuple(sorted(set(map(lambda x: x & 3, arr))))
        mod8_set = tuple(sorted(set(map(lambda x: x & 7, arr))))
        sum_mod = sum(arr) % mod_l
        ang_scale = 2.0 * math.pi / float(mod_l)
        re_1 = sum(map(lambda x: math.cos(ang_scale * float(x)), arr)) / float(max(1, len(arr)))
        im_1 = sum(map(lambda x: math.sin(ang_scale * float(x)), arr)) / float(max(1, len(arr)))
        non_cyc_min = min(filter(lambda x: x not in (1, 5, 17), arr))
        return {
            "min": arr[0],
            "non_1_5_17_min": non_cyc_min,
            "mod4_support": mod4_set,
            "mod8_support": mod8_set,
            "sum_mod_2L": sum_mod,
            "fourier_r1_re": round(re_1, 6),
            "fourier_r1_im": round(im_1, 6),
        }

    return {
        "horizon_L": eff_l,
        "modulus_2L": mod_l,
        "cardinality_C_L": n_card,
        "density_in_odds": round(float(n_card) / float(mod_l >> 1), 6),
        "parseval_rms_floor": round(1.0 / math.sqrt(float(max(1, n_card))), 6),
        "z_plus_1_profile": _profile(z_pos),
        "z_minus_1_reflected_profile": _profile(z_neg),
        "matched_random_odd_null_profile": _profile(rand_ctrl),
    }


def audit_idea_spec(spec: Dict[str, object]) -> Dict[str, object]:
    """Screen a candidate post-#598 idea JSON against Conditions C1-C5 and override rules."""
    name = str(spec.get("name", "UnnamedIdea"))
    baby = str(spec.get("baby_problem", "")).upper()
    valid_baby = baby in ("A", "B", "C")

    checks: Tuple[Tuple[str, bool, str], ...] = (
        (
            "valid_baby_problem",
            valid_baby,
            "Must target updated post-#598 canonical Baby Problem 'A', 'B', or 'C'.",
        ),
        (
            "C1_retains_phase_or_exact_algebra",
            bool(spec.get("retains_phase_or_exact_algebra", False)),
            "Avoids unsigned triangle inequality / shell-wise CS (capped at 0.96693 even if g_4 = 0).",
        ),
        (
            "C2_couples_x0_plus_c",
            bool(spec.get("couples_x0_plus_c", False)),
            "Explicitly bounds x_0 + c inside #594 tube (defeats Foil 1d) and leverages #596 aperiodicity.",
        ),
        (
            "C3_handles_regime_b_linear_runs",
            bool(spec.get("handles_regime_b_linear_runs", False)),
            "Remains non-vacuous in Regime B (k ~ 0.241 L, log q_j / A ~ 0.85) with short runs u_j <= 8.",
        ),
        (
            "C4_beats_baby_baseline_multi_scale",
            bool(spec.get("beats_baby_baseline_multi_scale", False)),
            "Monotone +epsilon margin across >= 3 horizons in WuScreeningHarness (champ_fp = 0) & random null.",
        ),
        (
            "C5_clears_post598_residual_traps",
            bool(spec.get("clears_post598_residual_traps", False)),
            "Addresses h_min = 2 (Baby A), composite a * 3^v off-backbone halo (Baby B), or m >= 3 / s >= 4 MITM locks (Baby C).",
        ),
    )

    failed = tuple(map(lambda c: c[0], filter(lambda c: not c[1], checks)))
    override: Optional[str] = (
        str(spec["counterexample_override"]).strip()
        if spec.get("counterexample_override")
        else None
    )

    if not failed:
        verdict = "APPROVED_FOR_WALL1_LAB_PROBE"
    elif valid_baby and override:
        verdict = "APPROVED_VIA_COUNTEREXAMPLE_OVERRIDE"
    else:
        verdict = "BLOCKED_PREFLIGHT_REDESIGN_ON_PAPER"

    return {
        "name": name,
        "baby_problem": baby,
        "verdict": verdict,
        "failed_conditions": failed,
        "counterexample_override": override,
        "condition_details": tuple(
            map(lambda c: {"id": c[0], "passed": c[1], "requirement": c[2]}, checks)
        ),
    }


def _ast_hygiene_check(path: pathlib.Path) -> Tuple[int, int, bool, bool]:
    """Verify zero imperative loops, zero multi/filtered comprehensions, zero em dashes, & APAF footer."""
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    nodes = tuple(ast.walk(tree))
    loops = len(tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)), nodes)))
    bad_comps = len(
        tuple(
            filter(
                lambda n: isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp))
                and (len(n.generators) > 1 or any(map(lambda g: bool(g.ifs), n.generators))),
                nodes,
            )
        )
    )
    no_em = "\u2014" not in src
    has_apaf = "# APAF Bioinformatics |" in src
    return (loops, bad_comps, no_em, has_apaf)


def run_self_test() -> int:
    """Self-test AST hygiene, post-#598 baseline values, exact-zero scan, and audit verdicts."""
    self_path = pathlib.Path(__file__).resolve()
    loops, bad_comps, no_em, has_apaf = _ast_hygiene_check(self_path)
    assert loops == 0 and bad_comps == 0, f"AST loop violation: loops={loops}, bad_comps={bad_comps}"
    assert no_em and has_apaf, "Style hygiene violation in check_baby_problem_gate.py"

    skill_md = self_path.parents[1] / "SKILL.md"
    if skill_md.exists():
        md_txt = skill_md.read_text(encoding="utf-8")
        assert "\u2014" not in md_txt, "SKILL.md contains forbidden U+2014 em dash"
        assert "<!-- APAF Bioinformatics |" in md_txt, "SKILL.md missing APAF footer"

    babies = canonical_baby_problems(0.06)
    assert len(babies) == 3
    # Verify exact #595 single-slice L^4 baseline (0.96374) and unsigned g4 = 0 CS ceiling (0.96693):
    assert abs(babies[1].baseline_value - 0.96374) < 2e-4, f"Unexpected Baby B baseline: {babies[1].baseline_value}"
    assert babies[1].unsigned_ceiling is not None
    assert abs(babies[1].unsigned_ceiling - 0.96693) < 2e-4, f"Unexpected CS ceiling: {babies[1].unsigned_ceiling}"

    scan = exact_zero_vs_null_scan(10, seed=7)
    assert scan["z_plus_1_profile"]["mod4_support"] == (3,)
    assert scan["z_minus_1_reflected_profile"]["mod4_support"] == (1,)
    assert scan["z_plus_1_profile"]["fourier_r1_im"] == round(
        -scan["z_minus_1_reflected_profile"]["fourier_r1_im"], 6
    )

    good = audit_idea_spec(
        {
            "name": "SignedOffBackbonePostnikovHaloTest",
            "baby_problem": "B",
            "retains_phase_or_exact_algebra": True,
            "couples_x0_plus_c": True,
            "handles_regime_b_linear_runs": True,
            "beats_baby_baseline_multi_scale": True,
            "clears_post598_residual_traps": True,
        }
    )
    assert good["verdict"] == "APPROVED_FOR_WALL1_LAB_PROBE"

    stale_trap = audit_idea_spec(
        {
            "name": "NaivePairwiseCollapseAtHmin2",
            "baby_problem": "A",
            "retains_phase_or_exact_algebra": True,
            "couples_x0_plus_c": True,
            "handles_regime_b_linear_runs": True,
            "beats_baby_baseline_multi_scale": True,
            "clears_post598_residual_traps": False,
        }
    )
    assert stale_trap["verdict"] == "BLOCKED_PREFLIGHT_REDESIGN_ON_PAPER"
    assert stale_trap["failed_conditions"] == ("C5_clears_post598_residual_traps",)

    over = audit_idea_spec(
        {
            "name": "CompositeOverrideTry",
            "baby_problem": "A",
            "counterexample_override": "Collective 4-block carry parity eliminates h_min = 2 cancellation",
        }
    )
    assert over["verdict"] == "APPROVED_VIA_COUNTEREXAMPLE_OVERRIDE"
    print("self-test: PASS")
    return 0


def run_workbench_smoke_check() -> Dict[str, object]:
    """Execute live post-#598 OOP workbench smoke checks across Baby A-C and Big-Picture probes."""
    if str(TOOLS_DIR) not in sys.path:
        sys.path.insert(0, str(TOOLS_DIR))
    from collatz_cbr.wall1_lab.post598_baby_frontier import (  # type: ignore
        BabyAShortRunAnalyzer,
        BabyAShortRunConfig,
        BabyBOffBackboneAnalyzer,
        BabyBOffBackboneConfig,
        BabyCMultiSplitAnalyzer,
        BabyCMultiSplitConfig,
    )
    from collatz_cbr.wall1_lab.post598_big_picture_synthesizer import (  # type: ignore
        BigPictureAperiodicCoreAnalyzer,
        BigPictureConfig,
    )

    rep_a = BabyAShortRunAnalyzer(BabyAShortRunConfig(max_orbit_steps=120)).analyze()
    rep_b = BabyBOffBackboneAnalyzer(
        BabyBOffBackboneConfig(
            fft_check_bits=(10,),
            large_b_scales=(24, 48, 64),
            slice_dp_bits=(16, 24),
        )
    ).analyze()
    rep_c = BabyCMultiSplitAnalyzer(BabyCMultiSplitConfig(jet_horizons=(10, 12))).analyze()
    rep_big = BigPictureAperiodicCoreAnalyzer(
        BigPictureConfig(corpus_horizons=(10, 12), shell_bits=(8,), horizon_multipliers=(2, 4))
    ).analyze()
    total_viols = rep_a.exact_viols + rep_b.exact_viols + rep_c.exact_viols + rep_big.exact_viols
    return {
        "workbench_ok": total_viols == 0,
        "total_exact_viols": total_viols,
        "baby_a_viols": rep_a.exact_viols,
        "baby_b_viols": rep_b.exact_viols,
        "baby_b_dp_recon_err": rep_b.dp_recon_max_err,
        "baby_c_viols": rep_c.exact_viols,
        "big_picture_viols": rep_big.exact_viols,
        "collatz_conjecture_closed": rep_big.collatz_conjecture_closed,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Post-#598 Collatz barrier-breaking pre-flight gate.")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true", help="Run internal AST and logic self-tests")
    mode.add_argument(
        "--list-baby-problems", action="store_true", help="List the 3 post-#598 +epsilon baby problems"
    )
    mode.add_argument("--exact-zero-scan", action="store_true", help="Compare Z_L^(+1) vs reflected & random null")
    mode.add_argument(
        "--verify-workbench",
        action="store_true",
        help="Run live OOP Baby A-C & Big-Picture workbench verification",
    )
    mode.add_argument("--audit", type=str, metavar="SPEC_JSON", help="Audit a candidate idea JSON spec")
    parser.add_argument("--horizon", type=int, default=12, help="Horizon L for --exact-zero-scan (4..20)")
    parser.add_argument("--delta", type=float, default=0.06, help="Window rate delta = k/B for Baby Problem B")
    args = parser.parse_args()

    if args.self_test:
        return run_self_test()
    if args.list_baby_problems:
        payload = tuple(map(lambda b: b.to_dict(), canonical_baby_problems(args.delta)))
        print(json.dumps({"baby_problems": payload}, indent=2))
        return 0
    if args.exact_zero_scan:
        print(json.dumps(exact_zero_vs_null_scan(args.horizon), indent=2))
        return 0
    if args.verify_workbench:
        wb_res = run_workbench_smoke_check()
        print(json.dumps(wb_res, indent=2))
        return 0 if bool(wb_res["workbench_ok"]) else 1
    spec_data = json.loads(pathlib.Path(args.audit).read_text(encoding="utf-8"))
    res = audit_idea_spec(spec_data)
    print(json.dumps(res, indent=2))
    return 0 if res["verdict"] != "BLOCKED_PREFLIGHT_REDESIGN_ON_PAPER" else 1


if __name__ == "__main__":
    sys.exit(main())

# APAF Bioinformatics | check_baby_problem_gate.py | Approved | 2026-12-20
