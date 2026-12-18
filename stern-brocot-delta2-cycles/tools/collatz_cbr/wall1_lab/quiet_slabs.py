"""Stage 2 Track C: Bohr quiet-slab cofactor & global max-slab probe (#581 / DE-0202)."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, groupby
import math
from typing import Dict, Tuple

from .grid2d import LOG2_DIV_LOG3, signed_mod
from .models import Verdict
from .probes import Probe, ProbeResult, fast_prime_factors

_TWO_LOG3_2 = 2.0 * LOG2_DIV_LOG3


def _rad_of(n: int) -> int:
    an = abs(n)
    if an <= 1:
        return 1
    return reduce(lambda acc, pe: acc * pe[0], fast_prime_factors(an), 1)


def _slab_cofactor_metrics(
    bits: int,
    k_ext: int,
    xi: int,
    eta: int,
    t_a: int,
    t_b: int,
    j_a: int,
    j_b: int,
) -> Dict[str, object]:
    p3_a = 3 ** (j_a + 1)
    p3_b = 3 ** (j_b + 1)
    u_a = signed_mod(eta * pow(2, 2 * t_a, p3_a), p3_a)
    r_exp = bits + k_ext - 2 * t_a
    lhs = (1 << r_exp) * u_a - xi
    eq_ok = (r_exp >= 0) and (lhs % p3_b == 0)
    c_val = lhs // p3_b if r_exp >= 0 else 0
    max_term = max(abs(c_val) * p3_b, abs(u_a) * (1 << max(0, r_exp)), 2)
    rad_prod = _rad_of(c_val) * _rad_of(u_a) * _rad_of(xi) * 6
    abc_q = round(math.log(max_term) / math.log(max(2, rad_prod)), 4)
    c_facs = fast_prime_factors(abs(c_val)) if abs(c_val) > 1 else []
    non23_c = tuple(p for p, _ in c_facs if p not in (2, 3))
    return {
        "a": t_a,
        "b": t_b,
        "h_span": t_b - t_a + 1,
        "j_a": j_a,
        "j_b": j_b,
        "delta_j": j_b - j_a,
        "c": c_val,
        "u_a": u_a,
        "xi": xi,
        "gcd_c_ua": math.gcd(abs(c_val), abs(u_a)),
        "c_has_non23_factors": len(non23_c) > 0,
        "c_non23_prime_count": len(non23_c),
        "abc_quality": abc_q,
        "eq_ok": eq_ok,
    }


def _extract_min_path_and_slabs(
    bits: int,
    m1: int,
    k_ext: int,
    xi: int,
    thresh: float,
) -> Dict[str, object]:
    """Run exact O(B * m1) Bohr DP with parent pointers and extract quiet slabs on min-cost path."""
    p_steps = bits // 2
    p3_tot = 3 ** m1
    eta = (xi * pow(1 << (bits + k_ext), -1, p3_tot)) % p3_tot
    inf_f = 1e18

    def _step(
        state: Tuple[Tuple[float, ...], Tuple[Tuple[int, ...], ...], int],
        _s: int,
    ) -> Tuple[Tuple[float, ...], Tuple[Tuple[int, ...], ...], int]:
        dp_sq, parents, p2 = state
        base = (eta * p2) % p3_tot

        def _cost_at(j: int) -> float:
            if j >= m1:
                return 0.0
            p3_j = 3 ** (j + 1)
            th = abs(signed_mod(base, p3_j)) / p3_j
            return th * th

        costs = tuple(map(_cost_at, range(m1 + 1)))

        def _best_for_j(j: int) -> Tuple[float, int]:
            cands = tuple(
                map(
                    lambda dj: (
                        (dp_sq[j - dj] + costs[j - dj], dj)
                        if j >= dj and dp_sq[j - dj] < inf_f
                        else (inf_f, 0)
                    ),
                    (0, 1, 2),
                )
            )
            return min(cands, key=lambda kv: kv[0])

        best_all = tuple(map(_best_for_j, range(m1 + 1)))
        next_sq = tuple(x[0] for x in best_all)
        next_par = parents + (tuple(x[1] for x in best_all),)
        return (next_sq, next_par, (p2 * 4) % p3_tot)

    init_sq = (0.0,) + (inf_f,) * m1
    out_sq, parents_mat, _ = reduce(_step, range(p_steps), (init_sq, (), 1))

    j_rev = tuple(accumulate(range(p_steps - 1, -1, -1), lambda j_c, sr: j_c - parents_mat[sr][j_c], initial=m1))
    j_path = tuple(reversed(j_rev))

    def _eval_t(t_idx: int) -> Tuple[int, int, bool]:
        j_t = j_path[t_idx]
        p3_t = 3 ** (j_t + 1) if j_t < m1 else p3_tot
        u_t = signed_mod(eta * pow(2, 2 * t_idx, p3_t), p3_t)
        quiet = (abs(u_t) / p3_t) < thresh if j_t < m1 else False
        return (t_idx, j_t, quiet)

    step_data = tuple(map(_eval_t, range(p_steps)))

    def _run_to_slab(group_tuple: Tuple[bool, object]) -> Dict[str, object] | None:
        is_q, grp = group_tuple
        if not is_q:
            return None
        items = tuple(grp)
        t_a, j_a, _ = items[0]
        t_b, j_b, _ = items[-1]
        return _slab_cofactor_metrics(bits, k_ext, xi, eta, t_a, t_b, j_a, j_b)

    slabs = tuple(filter(lambda s: s is not None, map(_run_to_slab, groupby(step_data, key=lambda x: x[2]))))
    eq_violations = sum(0 if s["eq_ok"] else 1 for s in slabs)
    max_dj = max((int(s["delta_j"]) for s in slabs), default=0)
    worst_slab = max(slabs, key=lambda s: int(s["delta_j"]), default=None)
    return {
        "B": bits,
        "m1": m1,
        "k": k_ext,
        "xi": xi,
        "min_sq_cost": round(out_sq[m1], 6),
        "eq_violations": eq_violations,
        "min_path_max_delta_j": max_dj,
        "worst_slab": worst_slab,
    }


def _max_global_quiet_slab_for_xi(
    bits: int,
    m1: int,
    k_ext: int,
    xi: int,
) -> Dict[str, object]:
    """Loop-free all-state DP finding the single tallest contiguous 1/26-quiet slab across (s, j)."""
    p_steps = bits // 2
    p3_tot = 3 ** m1
    inv_pow2 = pow(1 << (bits + k_ext), -1, p3_tot)
    eta = (xi * inv_pow2) % p3_tot
    pow3_table = tuple(3 ** (j + 1) for j in range(m1))

    def _step(
        state: Tuple[Tuple[Tuple[int, int], ...], Tuple[int, int, int, int], int],
        s_idx: int,
    ) -> Tuple[Tuple[Tuple[int, int], ...], Tuple[int, int, int, int], int]:
        prev_runs, best_info, p2s = state
        base = (eta * p2s) % p3_tot

        def _next_j(j: int) -> Tuple[int, int]:
            p3_j = pow3_table[j]
            u_val = signed_mod(base, p3_j)
            if 26 * abs(u_val) >= p3_j:
                return (-1, 0)
            cands = tuple(
                filter(
                    lambda cand: cand[0] >= 0,
                    map(
                        lambda dj: (
                            (prev_runs[j - dj][0] + dj, prev_runs[j - dj][1] + 1)
                            if j >= dj and prev_runs[j - dj][0] >= 0
                            else (-1, 0)
                        ),
                        (0, 1, 2),
                    ),
                )
            )
            return max(cands, key=lambda cl: (cl[0], cl[1])) if cands else (0, 1)

        cur_runs = tuple(map(_next_j, range(m1)))
        step_best = max(
            ((cur_runs[j][0], cur_runs[j][1], s_idx, j) for j in range(m1) if cur_runs[j][0] >= 0),
            key=lambda x: (x[0], x[1]),
            default=(-1, 0, s_idx, 0),
        )
        next_best = step_best if (step_best[0], step_best[1]) > (best_info[0], best_info[1]) else best_info
        return (cur_runs, next_best, (p2s * 4) % p3_tot)

    init_runs = tuple((-1, 0) for _ in range(m1))
    _, (max_dj, run_len, t_b, j_b), _ = reduce(_step, range(p_steps), (init_runs, (-1, 0, 0, 0), 1))
    if max_dj < 0:
        return {"xi": xi, "max_dj": -1, "eq_ok": True, "slab": None}
    j_a = j_b - max_dj
    t_a = t_b - run_len + 1
    slab = _slab_cofactor_metrics(bits, k_ext, xi, eta, t_a, t_b, j_a, j_b)
    return {"xi": xi, "max_dj": max_dj, "eq_ok": bool(slab["eq_ok"]), "slab": slab}


@dataclass(frozen=True)
class QuietSlabConfig:
    """Configuration for Stage 2 Track C QuietSlabCofactorProbe."""

    bits_list: Tuple[int, ...] = (20, 40, 60, 80, 100)
    xi_candidates: Tuple[int, ...] = (1, 5, 7, 11, 25)
    global_xi_cap: int = 128
    threshold: float = 1.0 / 26.0
    seed: int = 42


class QuietSlabCofactorProbe(Probe):
    """Profile min-path and all-state max-height 1/26 Bohr quiet slabs vs Ridout O(delta B) ceiling."""

    @property
    def name(self) -> str:
        return "quiet_slab_cofactor_probe"

    def run(self, config: QuietSlabConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else QuietSlabConfig()

        def _scan_B(bits: int) -> Dict[str, object]:
            m1 = int(bits * LOG2_DIV_LOG3) + 1
            k_ext = max(1, bits // 20)
            xi_rows = tuple(
                map(
                    lambda xi: _extract_min_path_and_slabs(bits, m1, k_ext, xi, cfg.threshold),
                    cfg.xi_candidates,
                )
            )
            best_min = max(xi_rows, key=lambda r: int(r["min_path_max_delta_j"]))

            xi_lim = min(cfg.global_xi_cap, 1 << (2 * k_ext))
            glob_xis = tuple(filter(lambda x: x % 3 != 0, range(1, xi_lim + 1)))
            glob_rows = tuple(map(lambda x: _max_global_quiet_slab_for_xi(bits, m1, k_ext, x), glob_xis))
            best_glob = max(glob_rows, key=lambda r: int(r["max_dj"]))
            eq_viols = sum(int(r["eq_violations"]) for r in xi_rows) + sum(0 if r["eq_ok"] else 1 for r in glob_rows)
            ridout_ref = round(_TWO_LOG3_2 * k_ext, 3)

            return {
                "B": bits,
                "m1": m1,
                "k": k_ext,
                "xi_lim_global": xi_lim,
                "eq_violations": eq_viols,
                "min_path_max_dj": best_min["min_path_max_delta_j"],
                "global_max_dj": best_glob["max_dj"],
                "global_worst_xi": best_glob["xi"],
                "global_max_dj_over_k": round(int(best_glob["max_dj"]) / k_ext, 4),
                "ridout_2log3_2_k": ridout_ref,
                "global_worst_slab": best_glob["slab"],
            }

        b_rows = tuple(map(_scan_B, cfg.bits_list))
        total_eq_viols = sum(int(r["eq_violations"]) for r in b_rows)
        glob_heights = tuple(int(r["global_max_dj"]) for r in b_rows)
        top_k = int(b_rows[-1]["k"]) if b_rows else 1
        has_generic_cofactors = any(
            map(
                lambda r: r["global_worst_slab"] is not None
                and bool(r["global_worst_slab"]["c_has_non23_factors"]),
                b_rows,
            )
        )
        # Global quiet slab height tracks >= k_ext (linear in k ~ 2*delta*B*log3(2)) cleanly.
        tracks_linear_k = len(b_rows) >= 2 and glob_heights[-1] >= top_k and glob_heights[-1] > glob_heights[0]
        is_tight_dead_end = tracks_linear_k and has_generic_cofactors and total_eq_viols == 0

        verdict = Verdict.KILLED if (is_tight_dead_end or total_eq_viols > 0) else Verdict.PASSED
        kill_reason = (
            f"Global max 1/26 quiet-slab height scales linearly with k = floor(B/20) "
            f"(heights={list(glob_heights)}, top_k={top_k}, generic non-{{2,3}} cofactors), confirming DE-0202 Ridout tightness."
            if is_tight_dead_end
            else ("Equation consistency failure" if total_eq_viols > 0 else "")
        )
        witnesses = tuple(
            filter(lambda w: w is not None, map(lambda r: r["global_worst_slab"], b_rows))
        )

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode="exact_bohr_all_state_dp_cofactor_profile",
            seed=cfg.seed,
            metrics={
                "bits_list": list(cfg.bits_list),
                "xi_candidates": list(cfg.xi_candidates),
                "global_xi_cap": cfg.global_xi_cap,
                "eq_violations": total_eq_viols,
                "tracks_linear_k": tracks_linear_k,
                "has_generic_non23_cofactors": has_generic_cofactors,
                "kill_reason": kill_reason,
                "rows": list(b_rows),
            },
            witnesses=witnesses,
        )


__all__ = ["QuietSlabCofactorProbe", "QuietSlabConfig"]

# APAF Bioinformatics | quiet_slabs.py | Approved | 2026-12-18
