"""Zero-loop Wall 2 effective zero-axiom power-of-3 quartic excision falsifier (`wall2_effective_power3_excision`).

Tests whether explicit bounded-cofactor ray excisions
`E_B = {+- a * 3^r mod 2^T : 1 <= a <= B, gcd(a, 6) = 1, 0 <= r < T}`
(plus pure `B = 1` power-of-3 excision) can yield a positive asymptotic power-saving
excess past PT #337's one-window Terras-Cramer ceiling `c'_0 = 0.050044472812`
without Subspace Theorem / `abc` axioms, and identifies surviving dyadic-shifted
coset satellites `+- (2^{T-k} +- 3^r)` governed by PT #339's Coset-Parseval law.

Reuses `exact_mu_spectrum_np` (`wall2_maynard_shmerkin_falsifier`) and `exact_mu_table_ac`
(`fourier_2adic`). Zero imperative loops (`for`/`while`), zero multi/filtered
comprehensions, Python `3.9.6`-safe, `HAS_NUMPY`-guarded with pure-stdlib fallback.
"""

from __future__ import annotations

from functools import reduce
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .disjoint_q1_primitives import HAS_NUMPY
from .fourier_2adic import exact_mu_table_ac
from .wall2_maynard_shmerkin_falsifier import CRAMER_CEILING_PT336, exact_mu_spectrum_np

if HAS_NUMPY:
    import numpy as np

# Exact saddle parameters matching PT #339 (`OddCMultiWindowQuarticAndCosetBarrierCore.lean`)
LOG2_THREE: float = math.log2(3.0)
P_CRAMER: float = 1.0 / LOG2_THREE
LAM_S: float = P_CRAMER / (1.0 - P_CRAMER)
TRIVIAL_QUARTIC_BASE: float = 1.0 + 6.0 * (LAM_S ** 2) + (LAM_S ** 4)
COSET_SATELLITE_GROWTH_EXP: float = math.log2(2.0 * (1.0 + LAM_S ** 2) / ((1.0 + LAM_S) ** 2))
SPIKE_AVG_GAMMA_EXPONENT: float = math.log2(((1.0 + LAM_S) ** 4) / (2.0 * ((1.0 + LAM_S ** 2) ** 2)))
GAMMA_MAX_DE0672A_PT339: float = 772162.0 / 1_000_000.0
LAM_OPT_UNEXCISED: float = 1.658355269742
C_EFF_TRIVIAL_OPT: float = (
    0.75
    - 0.25 * math.log2(1.0 + 6.0 * (LAM_OPT_UNEXCISED ** 2) + (LAM_OPT_UNEXCISED ** 4))
    + P_CRAMER * math.log2(LAM_OPT_UNEXCISED)
)
DEFAULT_COFACTOR_BOUNDS: Tuple[int, ...] = (1, 5, 13, 31, 63, 127)
DEFAULT_HORIZONS: Tuple[int, ...] = (8, 10, 12, 14, 16, 18)


def c_eff_from_normalized_m4_avg(m4_avg_norm: float, t_len: int, lam_val: float = LAM_S) -> float:
    """Compute effective quartic exponent from `M_4_avg = mean_{odd} |G_T / (1+lam)^T|^4`."""
    if m4_avg_norm <= 0.0 or t_len <= 0:
        return 1.0
    p_val = lam_val / (1.0 + lam_val)
    mu4_per_bit = (math.log2(m4_avg_norm) / float(t_len)) + 4.0 * math.log2(1.0 + lam_val)
    return 0.75 - 0.25 * mu4_per_bit + p_val * math.log2(lam_val)


def c_eff_from_normalized_m4_sum(m4_sum_norm: float, t_len: int, lam_val: float = LAM_S) -> float:
    """Compute un-divided finite-`T` Holder exponent from `sum_{odd} |G_T / (1+lam)^T|^4`."""
    if m4_sum_norm <= 0.0 or t_len <= 0:
        return 1.0
    p_val = lam_val / (1.0 + lam_val)
    mu4_sum_per_bit = (math.log2(m4_sum_norm) / float(t_len)) + 4.0 * math.log2(1.0 + lam_val)
    return 0.75 - 0.25 * mu4_sum_per_bit + p_val * math.log2(lam_val)


def c_eff_trivial_fourth(lam_val: float) -> float:
    """Closed-form trivial quartic exponent `cEffTrivialFourth(lam)` matching PT #339."""
    p_val = 1.0 / LOG2_THREE
    base = 1.0 + 6.0 * (lam_val ** 2) + (lam_val ** 4)
    return 0.75 - 0.25 * math.log2(base) + p_val * math.log2(lam_val)


def build_cofactor_power3_excision_set(t_len: int, max_cofactor_b: int) -> Tuple[int, ...]:
    """Return sorted unique odd residues `+- a * 3^r mod 2^T` (`1 <= a <= B, gcd(a, 6) = 1, 0 <= r < T`)."""
    mod = 1 << t_len
    mask = mod - 1
    cofactors = tuple(filter(lambda a: math.gcd(a, 6) == 1, range(1, max_cofactor_b + 1)))

    def _pow3_acc(acc: Tuple[int, ...], _r: int) -> Tuple[int, ...]:
        return acc + ((acc[-1] * 3) & mask,)

    pow3_vals = reduce(_pow3_acc, range(max(0, t_len - 1)), (1,))

    def _for_cofactor(acc: frozenset, a_val: int) -> frozenset:
        pos = map(lambda pw: (a_val * pw) & mask, pow3_vals)
        neg = map(lambda pw: (-a_val * pw) & mask, pow3_vals)
        return acc.union(pos).union(neg)

    exc_set = reduce(_for_cofactor, cofactors, frozenset())
    return tuple(sorted(exc_set))


def _odd_pow4(t_len: int, a_val: int, c_val: int, p_val: float) -> object:
    """Return normalized odd-frequency fourth-power array or tuple `|mu_hat_T(xi)|^4`."""
    mod = 1 << t_len
    if HAS_NUMPY:
        spec = exact_mu_spectrum_np(t_len, p_val, a_val, c_val)
        mags = np.abs(spec[np.arange(1, mod, 2, dtype=np.int64)])
        return mags ** 4
    spec_t = exact_mu_table_ac(t_len, p_val, a_val, c_val)
    return tuple(map(lambda xi: abs(spec_t[xi]) ** 4, range(1, mod, 2)))


def _signed_mod_rep(xi: int, mod: int) -> int:
    """Return minimal signed representative in `(-mod/2, mod/2]`."""
    return xi - mod if xi > (mod // 2) else xi


def identify_dyadic_power3_twin(xi_signed: int, t_len: int, max_k: int = 4) -> Optional[str]:
    """Identify whether `xi_signed` equals `+- (2^{T-k} +- 3^r)` for small `k`."""
    target = abs(xi_signed)
    max_r = max(1, int(math.ceil(float(t_len) * math.log(2.0) / math.log(3.0))) + 1)

    def _check_r(k_val: int, r_val: int) -> Optional[str]:
        p2 = 1 << (t_len - k_val)
        p3 = 3 ** r_val
        if target == abs(p2 - p3):
            return f"2^{t_len - k_val}-3^{r_val}" if p2 >= p3 else f"3^{r_val}-2^{t_len - k_val}"
        if target == p2 + p3:
            return f"2^{t_len - k_val}+3^{r_val}"
        return None

    def _scan_k(k_val: int) -> Optional[str]:
        hits = tuple(filter(lambda s: s is not None, map(lambda r: _check_r(k_val, r), range(max_r))))
        return hits[0] if hits else None

    k_hits = tuple(filter(lambda s: s is not None, map(_scan_k, range(1, min(max_k + 1, t_len)))))
    return k_hits[0] if k_hits else None


def _coset_satellite_cost_bits(t_len: int) -> Dict[str, float]:
    """Compare Baker/Matveev effective excision bits vs. PT #339 Coset-Parseval lower bound."""
    raw_gap = SPIKE_AVG_GAMMA_EXPONENT - GAMMA_MAX_DE0672A_PT339
    baker_log_budget_bits = math.log2(max(2.0, float(t_len) * math.log(float(t_len))))
    min_exp_excision_bits = 0.004316 * float(t_len)
    return {
        "coset_satellite_growth_exp": round(COSET_SATELLITE_GROWTH_EXP, 8),
        "spike_avg_gamma_exp": round(SPIKE_AVG_GAMMA_EXPONENT, 8),
        "gamma_max_de0672a": round(GAMMA_MAX_DE0672A_PT339, 8),
        "gamma_deficit_vs_de0672a": round(raw_gap, 8),
        "baker_effective_excision_bits": round(baker_log_budget_bits, 4),
        "min_de0673c_excision_bits": round(min_exp_excision_bits, 4),
    }


def _top_surviving_residues(
    t_len: int,
    odd_pow4: object,
    excised_set: Tuple[int, ...],
    total_m4_sum: float,
    limit: int = 4,
) -> List[Dict[str, object]]:
    """Return top `limit` surviving odd residues after removing `excised_set`."""
    mod = 1 << t_len

    def _fmt(xi: int, val: float) -> Dict[str, object]:
        xs = _signed_mod_rep(xi, mod)
        return {
            "xi_mod": xi,
            "xi_signed": xs,
            "m4_share": round(val / total_m4_sum, 6) if total_m4_sum > 0.0 else 0.0,
            "dyadic_twin": identify_dyadic_power3_twin(xs, t_len),
        }

    if HAS_NUMPY:
        arr = np.array(odd_pow4, copy=True)
        if excised_set:
            exc_idx = np.array(tuple(map(lambda xi: xi // 2, excised_set)), dtype=np.int64)
            arr[exc_idx] = -1.0
        k_take = min(limit, int(arr.shape[0]))
        top_pos = np.argpartition(arr, -k_take)[-k_take:]
        top_sorted = top_pos[np.argsort(-arr[top_pos])]
        rows = map(lambda p: _fmt(2 * int(p) + 1, float(arr[int(p)])), top_sorted)
        return list(filter(lambda r: float(r["m4_share"]) > 0.0, rows))

    exc_fs = frozenset(excised_set)
    vals_t: Tuple[float, ...] = odd_pow4  # type: ignore[assignment]
    surv = filter(lambda pair: (2 * pair[0] + 1) not in exc_fs, enumerate(vals_t))
    top_p = sorted(surv, key=lambda pair: -pair[1])[:limit]
    return list(map(lambda pair: _fmt(2 * pair[0] + 1, pair[1]), top_p))


def evaluate_excision_horizon(
    t_len: int,
    cofactor_bounds: Sequence[int] = DEFAULT_COFACTOR_BOUNDS,
    a_val: int = 3,
    c_val: int = 1,
    p_val: float = P_CRAMER,
) -> Dict[str, object]:
    """Audit un-excised and bounded-cofactor `E_B` excised quartic exponents at horizon `t_len`."""
    mod = 1 << t_len
    n_odd = mod // 2
    lam_val = p_val / (1.0 - p_val)
    odd_pow4 = _odd_pow4(t_len, a_val, c_val, p_val)
    total_m4_sum = float(np.sum(odd_pow4)) if HAS_NUMPY else float(sum(odd_pow4))  # type: ignore[arg-type]
    base_avg = total_m4_sum / float(n_odd)
    c_eff_avg_unexc = c_eff_from_normalized_m4_avg(base_avg, t_len, lam_val)
    c_eff_sum_unexc = c_eff_from_normalized_m4_sum(total_m4_sum, t_len, lam_val)

    def _eval_b(b_val: int) -> Dict[str, object]:
        exc_set = build_cofactor_power3_excision_set(t_len, b_val)
        if HAS_NUMPY:
            exc_idx = np.array(tuple(map(lambda xi: xi // 2, exc_set)), dtype=np.int64)
            exc_sum = float(np.sum(odd_pow4[exc_idx])) if exc_idx.size > 0 else 0.0
        else:
            exc_fs = frozenset(exc_set)
            vals_t: Tuple[float, ...] = odd_pow4  # type: ignore[assignment]
            exc_sum = float(
                sum(map(lambda pair: pair[1] if (2 * pair[0] + 1) in exc_fs else 0.0, enumerate(vals_t)))
            )
        rem_sum = max(0.0, total_m4_sum - exc_sum)
        rem_avg = rem_sum / float(n_odd)
        rem_share = (rem_sum / total_m4_sum) if total_m4_sum > 0.0 else 0.0
        # Exact shift in c_eff produced purely by removing share (1 - rem_share)
        c_eff_shift = (-0.25 * math.log2(rem_share) / float(t_len)) if rem_share > 0.0 else 1.0
        return {
            "B": b_val,
            "excised_count": len(exc_set),
            "excised_card_frac": round(float(len(exc_set)) / float(n_odd), 6),
            "excised_m4_share": round((exc_sum / total_m4_sum) if total_m4_sum > 0.0 else 0.0, 6),
            "residual_m4_share": round(rem_share, 6),
            "c_eff_avg_residual": round(c_eff_from_normalized_m4_avg(rem_avg, t_len, lam_val), 6),
            "c_eff_sum_residual": round(c_eff_from_normalized_m4_sum(rem_sum, t_len, lam_val), 6),
            "c_eff_excision_shift": round(c_eff_shift, 6),
            "top_surviving": _top_surviving_residues(t_len, odd_pow4, exc_set, total_m4_sum, limit=4),
        }

    b_rows = list(map(_eval_b, cofactor_bounds))
    return {
        "T": t_len,
        "a": a_val,
        "c": c_val,
        "n_odd": n_odd,
        "tot_m4_times_T4": round(total_m4_sum * (float(t_len) ** 4), 6),
        "c_eff_avg_unexcised": round(c_eff_avg_unexc, 6),
        "c_eff_sum_unexcised": round(c_eff_sum_unexc, 6),
        "b1_excised_share": b_rows[0]["excised_m4_share"] if b_rows else 0.0,
        "b_rows": b_rows,
        "satellite_cost": _coset_satellite_cost_bits(t_len),
    }


def check_pm_c_and_5x1_foil_symmetry(t_len: int = 12) -> Dict[str, float]:
    """Verify exact `-c` pointwise modulus invariance, `+5` moment invariance, and `5x+1` departure."""
    def _stats(a_v: int, c_v: int, p_v: float) -> Tuple[object, float, float]:
        p4 = _odd_pow4(t_len, a_v, c_v, p_v)
        if HAS_NUMPY:
            return (p4, float(np.sum(p4)), float(np.max(p4)))
        pt: Tuple[float, ...] = p4  # type: ignore[assignment]
        return (pt, float(sum(pt)), float(max(pt)))

    p4_p1, m4_p1, mx_p1 = _stats(3, 1, P_CRAMER)
    p4_m1, m4_m1, mx_m1 = _stats(3, -1, P_CRAMER)
    _, m4_p5, mx_p5 = _stats(3, 5, P_CRAMER)
    _, m4_5x1, mx_5x1 = _stats(5, 1, 1.0 / math.log2(5.0))
    if HAS_NUMPY:
        pt_neg = float(np.max(np.abs(p4_p1 - p4_m1)))
    else:
        pt_neg = max(map(lambda pair: abs(pair[0] - pair[1]), zip(p4_p1, p4_m1)))  # type: ignore[arg-type]
    return {
        "T": float(t_len),
        "pointwise_m4_diff_3xp1_vs_3xm1": pt_neg,
        "rel_m4_diff_3xp1_vs_3xm1": abs(m4_p1 - m4_m1) / max(m4_p1, 1e-30),
        "rel_m4_diff_3xp1_vs_3xp5": abs(m4_p1 - m4_p5) / max(m4_p1, 1e-30),
        "rel_max_diff_3xp1_vs_3xp5": abs(mx_p1 - mx_p5) / max(mx_p1, 1e-30),
        "rel_m4_diff_3xp1_vs_5xp1": abs(m4_p1 - m4_5x1) / max(m4_p1, 1e-30),
        "rel_max_diff_3xp1_vs_5xp1": abs(mx_p1 - mx_5x1) / max(mx_p1, 1e-30),
    }


def evaluate_power3_excision_with_proof_lab(
    horizon_rows: Sequence[Dict[str, object]],
) -> Dict[str, object]:
    """Screen bounded-cofactor power-of-3 excision through `proof_lab` TwinWorld & auto-handle."""
    try:
        from proof_lab import (  # type: ignore[import-not-found]
            CandidateInvariant,
            TwinInstance,
            TwinWorldSandbox,
            build_wall2_micro_context,
            distil_from_twin_verdict,
        )
    except ImportError:
        return {"proof_lab_available": False}

    def _row_to_inst(row: Dict[str, object], role: str, suffix: str) -> TwinInstance:
        b1_row = row["b_rows"][0]  # type: ignore[index]
        return TwinInstance(
            instance_id=f"T{row['T']}_{suffix}",
            scale=int(row["T"]),  # type: ignore[arg-type]
            role=role,
            payload={
                "c_eff_sum_b1": float(b1_row["c_eff_sum_residual"]),  # type: ignore[index]
                "c_eff_margin_sum_b1": float(b1_row["c_eff_sum_residual"]) - CRAMER_CEILING_PT336,  # type: ignore[index]
                "residual_share_b1": float(b1_row["residual_m4_share"]),  # type: ignore[index]
            },
            description=f"Horizon T={row['T']} ({suffix})",
        )

    targets = tuple(map(lambda r: _row_to_inst(r, "target", "3xp1_excised_B1"), horizon_rows))
    twins = tuple(map(lambda r: _row_to_inst(r, "adversarial_twin", "3xp5_mirror"), horizon_rows))
    sandbox = TwinWorldSandbox(
        domain="wall2_fixed_barrier",
        sandbox_name="wall2_power3_excision_foil_world",
        instances=targets + twins,
    )
    cand = CandidateInvariant(
        invariant_id="w2_bounded_power3_ray_excision_b1",
        title="Bounded-Cofactor +-3^r Ray Excision Past PT #337/PT #339",
        family_tag="power3_excision",
        handle_tags=("H_W2_COSET_PARSEVAL",),
        eval_score=lambda inst: float(inst.payload.get("c_eff_margin_sum_b1", -1.0)),
        threshold=0.0001,
        target_above_threshold=True,
    )
    verdict = sandbox.screen_batch((cand,)).verdicts[0]
    eng, reg, handles = build_wall2_micro_context("wall2_micro_eff")
    distil_red = distil_from_twin_verdict(verdict, eng, reg, handles, existing_handle_ids=("H_W2_COSET_PARSEVAL",))
    distil_new = distil_from_twin_verdict(verdict, eng, reg, handles, existing_handle_ids=())
    return {
        "proof_lab_available": True,
        "twin_status": verdict.status,
        "killed_reason": verdict.killed_reason,
        "min_separation_margin": round(verdict.min_separation_margin, 6),
        "auto_handle_decision_with_existing": distil_red.decision,
        "auto_handle_is_redundant": distil_red.is_redundant,
        "auto_handle_marginal_bits_if_new": distil_new.marginal_bits,
    }


def run_track_c_effective_excision_audit(
    horizons: Sequence[int] = DEFAULT_HORIZONS,
    cofactor_bounds: Sequence[int] = DEFAULT_COFACTOR_BOUNDS,
) -> Dict[str, object]:
    """Run complete Track C (`wall2_micro_eff`) bounded-cofactor `+-a*3^r` excision audit."""
    rows = list(map(lambda t: evaluate_excision_horizon(t, cofactor_bounds), horizons))
    sym_check = check_pm_c_and_5x1_foil_symmetry(t_len=12)
    lab_audit = evaluate_power3_excision_with_proof_lab(rows)
    max_t = rows[-1]
    return {
        "track": "TrackC_wall2_micro_eff",
        "collatz_conjecture_closed": False,
        "unconditional_c_prime_gt_cramer_achieved": False,
        "numpy_used": HAS_NUMPY,
        "constants": {
            "c_prime_0_pt337": CRAMER_CEILING_PT336,
            "lam_s": round(LAM_S, 10),
            "c_eff_trivial_opt_pt339": round(C_EFF_TRIVIAL_OPT, 10),
            "coset_satellite_growth_exp": round(COSET_SATELLITE_GROWTH_EXP, 10),
            "spike_avg_gamma_exp": round(SPIKE_AVG_GAMMA_EXPONENT, 10),
            "gamma_max_de0672a_pt339": round(GAMMA_MAX_DE0672A_PT339, 10),
        },
        "horizons": list(horizons),
        "cofactor_bounds": list(cofactor_bounds),
        "pm_c_and_5x1_symmetry": sym_check,
        "top_horizon_b1_summary": max_t["b_rows"][0],  # type: ignore[index]
        "top_horizon_bmax_summary": max_t["b_rows"][-1],  # type: ignore[index]
        "rows": rows,
        "proof_lab_audit": lab_audit,
    }


__all__ = [
    "COSET_SATELLITE_GROWTH_EXP",
    "C_EFF_TRIVIAL_OPT",
    "DEFAULT_COFACTOR_BOUNDS",
    "DEFAULT_HORIZONS",
    "GAMMA_MAX_DE0672A_PT339",
    "LAM_S",
    "LOG2_THREE",
    "P_CRAMER",
    "SPIKE_AVG_GAMMA_EXPONENT",
    "build_cofactor_power3_excision_set",
    "c_eff_from_normalized_m4_avg",
    "c_eff_from_normalized_m4_sum",
    "c_eff_trivial_fourth",
    "check_pm_c_and_5x1_foil_symmetry",
    "evaluate_excision_horizon",
    "evaluate_power3_excision_with_proof_lab",
    "identify_dyadic_power3_twin",
    "run_track_c_effective_excision_audit",
]

# APAF Bioinformatics | wall2_effective_power3_excision.py | Approved | 2027-01-01
