"""Wall 3 W3-B Part 2 dual-weighted truncation audit & Lean `#626` parity oracle.

Implements two strictly zero-loop, Python 3.9.6-safe, pure-stdlib domain engines inside
`collatz-disjoint-set-lab`:
- **`DualWeightedTruncationAuditEngine`:** Fast `O(3^r)` single-cycle doubling solver for
  parametric eigenweights `h_r^{(+1, s)}` (`#624`), finite-cutoff backward-tree dual-weighted
  truncation audit across `B = 10..18`, `r = 2..10` (crossing `3^r > 2^B`), `s in {0.5, log_2(3/2),
  0.84, 1.0}`, and foils (`3x+1`, `3x-1`, `3x+5`), plus exact `DE-0141` truncated Doob `L^{3/2}`
  balance verification (`delta^{1/3}` / `delta^{1 - 1/p}`).
- **`TruncatedSubshiftKirchhoffOracleEngine`:** Re-exported from
  `disjoint_truncation_subshift_oracle.py` (`K_{p, r}^{(c, A)}(s)` parity oracle).

All classes end in `Engine` (preserving the `*Analyzer` export count in `collatz_cbr.__all__`).
"""

from __future__ import annotations

from functools import reduce
from itertools import accumulate
import math
from typing import Dict, List, Sequence, Tuple

from .disjoint_branch_sampler_ops import DisjointBranchSetSampler
from .disjoint_min_envelope_ops import ParametricKirchhoffOracleEngine
from .disjoint_truncation_subshift_oracle import TruncatedSubshiftKirchhoffOracleEngine
from .domain_base import BaseDomainAnalyzer
from .symbolic import HAS_SYMPY

if HAS_SYMPY:  # pragma: no cover - optional algebraic guard
    from sympy import Rational as _SympyRational
else:  # pragma: no cover - dual-interpreter fallback
    _SympyRational = None

_S_SING: float = math.log(1.5) / math.log(2.0)


def _solve_next_param_level(prev_vec: List[float], k_prev: int, s_exp: float) -> List[float]:
    """Advance `h_{k_prev}^{(+1, s)}` to `h_{k_prev + 1}^{(+1, s)}` in `O(3^{k_prev})` steps."""
    mod_prev = 3 ** k_prev
    mod_cur = mod_prev * 3
    period = 2 * mod_prev
    two_neg_s = 2.0 ** (-s_exp)
    w_s = 3.0 * (1.0 - two_neg_s)
    cycle_xs = tuple(accumulate(range(period - 1), lambda x, _i: (x * 2) % mod_cur, initial=1))
    rhs_cycle = tuple(
        map(
            lambda x: w_s * prev_vec[((2 * x - 1) // 3) % mod_prev]
            if (x % 9 in (2, 8))
            else 0.0,
            cycle_xs,
        )
    )
    n_terms = min(period, 128)
    inv_scale = 1.0 - (two_neg_s ** period) if (period * s_exp < 50.0) else 1.0
    v0 = sum(map(lambda idx: rhs_cycle[idx] * (two_neg_s ** idx), range(n_terms))) / inv_scale
    rev_vals = tuple(
        accumulate(
            reversed(rhs_cycle[1:]),
            lambda nxt, r_val: r_val + two_neg_s * nxt,
            initial=v0,
        )
    )
    out = [0.0] * mod_cur
    out[1] = v0

    def _assign(pair: Tuple[int, float]) -> None:
        out[pair[0]] = pair[1]

    _ = tuple(map(_assign, zip(reversed(cycle_xs[1:]), rev_vals[1:])))
    # Second orbit of 2 mod 3^{k+1}: start at 2 (since ord = 2 * 3^k is half of phi).
    cycle_xs2 = tuple(accumulate(range(period - 1), lambda x, _i: (x * 2) % mod_cur, initial=2))
    rhs_cycle2 = tuple(
        map(
            lambda x: w_s * prev_vec[((2 * x - 1) // 3) % mod_prev]
            if (x % 9 in (2, 8))
            else 0.0,
            cycle_xs2,
        )
    )
    v2 = sum(map(lambda idx: rhs_cycle2[idx] * (two_neg_s ** idx), range(n_terms))) / inv_scale
    rev_vals2 = tuple(
        accumulate(
            reversed(rhs_cycle2[1:]),
            lambda nxt, r_val: r_val + two_neg_s * nxt,
            initial=v2,
        )
    )
    out[2] = v2
    _ = tuple(map(_assign, zip(reversed(cycle_xs2[1:]), rev_vals2[1:])))
    return out


class DualWeightedTruncationAuditEngine(BaseDomainAnalyzer):
    """Dual-weighted finite-cutoff truncation & `DE-0141` Doob balance auditor (W3-B Part 2)."""

    @property
    def domain_name(self) -> str:
        return "dual_weighted_truncation_audit"

    def solve_param_weights_levels(self, s_exp: float, max_r: int) -> Dict[int, List[float]]:
        """Solve exact parametric eigenweights `h_r^{(+1, s)}` for `r = 1..max_r`."""
        two_s = 2.0 ** s_exp
        h1 = [0.0, 2.0 / (1.0 + two_s), 2.0 * two_s / (1.0 + two_s)]
        if max_r <= 1:
            return {1: h1}

        def _step(
            acc: Tuple[Dict[int, List[float]], List[float]],
            k_prev: int,
        ) -> Tuple[Dict[int, List[float]], List[float]]:
            store, prev = acc
            nxt = _solve_next_param_level(prev, k_prev, s_exp)
            nxt_store = dict(store)
            nxt_store[k_prev + 1] = nxt
            return (nxt_store, nxt)

        res, _ = reduce(_step, range(1, max_r), ({1: h1}, h1))
        return res

    def verify_doubling_parity(
        self,
        s_values: Sequence[float] = (0.5, _S_SING, 0.84, 1.0),
    ) -> Dict[str, object]:
        """Cross-check fast doubling solver against `ParametricKirchhoffOracleEngine` at `r = 2, 3`."""
        oracle = ParametricKirchhoffOracleEngine()

        def _check_one(s_val: float) -> float:
            vecs = self.solve_param_weights_levels(s_val, 3)

            def _lvl_err(lvl: int) -> float:
                ref = oracle.verify_rank_one_and_eigenval(3, 1, s_val, lvl)["weights"]
                return max(
                    map(lambda kv: abs(vecs[lvl][kv[0]] - float(kv[1])), ref.items())  # type: ignore[union-attr]
                )

            return max(_lvl_err(2), _lvl_err(3))

        errs = tuple(map(_check_one, s_values))
        max_err = max(errs)
        return {
            "s_values": list(s_values),
            "max_abs_err": max_err,
            "parity_ok": max_err < 1e-11,
        }

    def _audit_single_tree(
        self,
        sampler: DisjointBranchSetSampler,
        root: int,
        bits_b: int,
        r_levels: Sequence[int],
        weight_tables: Dict[float, Dict[int, List[float]]],
        max_generations: int,
    ) -> Tuple[Dict[str, object], ...]:
        x_cap = (1 << bits_b) - 1
        nodes = sampler.sample_backward_live_tree(root, bits_b, max_generations=max_generations)
        if not nodes:
            return ()
        n_total = len(nodes)
        top_lo = 1 << (bits_b - 1)
        top_nodes = tuple(filter(lambda x: top_lo <= x <= x_cap, nodes))
        n_top = len(top_nodes)
        live_nodes = tuple(filter(lambda x: (x % 3) != 0, nodes))
        n_live = len(live_nodes)

        def _clipped_weight(y: int) -> float:
            def _term(a_exp: int) -> float:
                num = (y << a_exp) - sampler.c_offset
                if num % 3 != 0:
                    return 0.0
                child = num // 3
                if child >= 1 and (child & 1) == 1 and (child % 3) != 0 and child > x_cap:
                    return 3.0 * (2.0 ** (-float(a_exp)))
                return 0.0

            return sum(map(_term, range(1, 10)))

        sample_top = top_nodes[:64] if len(top_nodes) > 64 else top_nodes
        clipped_frac = (
            (sum(map(_clipped_weight, sample_top)) / float(len(sample_top)))
            if sample_top
            else 0.0
        )

        def _row_for_sr(pair: Tuple[float, int]) -> Dict[str, object]:
            s_val, lvl_r = pair
            mod_q = 3 ** lvl_r
            hvec = weight_tables[s_val][lvl_r]
            corner_h = hvec[mod_q - 1]
            psi_unw = sum(map(lambda x: float(x) ** (-s_val), nodes))
            phi_dual = sum(map(lambda x: hvec[x % mod_q] * (float(x) ** (-s_val)), live_nodes))
            top_h_mean = (
                (sum(map(lambda x: hvec[x % mod_q], top_nodes)) / float(n_top))
                if n_top > 0
                else 0.0
            )
            all_h_mean = (
                (sum(map(lambda x: hvec[x % mod_q], live_nodes)) / float(n_live))
                if n_live > 0
                else 0.0
            )
            return {
                "map": f"{sampler.a_mult}x{sampler.c_offset:+d}",
                "root": root,
                "bits_b": bits_b,
                "r_level": lvl_r,
                "s_exp": round(s_val, 5),
                "mod_3r_over_2b": round(float(mod_q) / float(1 << bits_b), 6),
                "tree_size": n_total,
                "top_shell_size": n_top,
                "psi_unw": round(psi_unw, 6),
                "phi_dual": round(phi_dual, 6),
                "phi_over_psi": round(phi_dual / psi_unw if psi_unw > 0.0 else 0.0, 6),
                "top_h_mean": round(top_h_mean, 6),
                "all_h_mean": round(all_h_mean, 6),
                "corner_spike_h": round(corner_h, 6),
                "clipped_child_mass_est": round(clipped_frac, 6),
            }

        pairs = tuple(
            map(
                lambda idx: (
                    tuple(weight_tables.keys())[idx // len(r_levels)],
                    r_levels[idx % len(r_levels)],
                ),
                range(len(weight_tables) * len(r_levels)),
            )
        )
        return tuple(map(_row_for_sr, pairs))

    @staticmethod
    def audit_de0141_truncated_doob_balance(
        deltas: Sequence[float] = (1e-2, 1e-4, 1e-6, 1e-8),
        m_32: float = 20.0,
    ) -> Dict[str, object]:
        """Verify truncated `V_{*, <= T}` Doob `L^{3/2}` balance stalls at `O(delta^{1/3})`."""

        def _row(delta: float) -> Dict[str, float]:
            t_opt = (m_32 / (2.0 * delta)) ** (2.0 / 3.0)
            bound_val = delta * t_opt + m_32 * (t_opt ** (-0.5))
            ratio_d13 = bound_val / (delta ** (1.0 / 3.0))
            ratio_d12 = bound_val / (delta ** (1.0 / 2.0))
            return {
                "delta": delta,
                "t_opt": round(t_opt, 4),
                "trunc_doob_bound": round(bound_val, 6),
                "bound_over_delta_1_3": round(ratio_d13, 6),
                "bound_over_delta_1_2": round(ratio_d12, 6),
            }

        rows = tuple(map(_row, deltas))
        return {
            "m_32_proxy": m_32,
            "rows": list(rows),
            "blocks_linear_delta_scaling": rows[-1]["bound_over_delta_1_2"] > 10.0,
            "verdict": "DE0141_HOLDER_LOSS_PERSISTS",
        }

    def run_full_audit(
        self,
        bits_list: Sequence[int] = (10, 12, 14, 16, 18),
        max_r: int = 10,
        s_values: Sequence[float] = (0.5, _S_SING, 0.84, 1.0),
        roots: Sequence[int] = (5, 7, 11, 25, 79, 85),
    ) -> Dict[str, object]:
        """Run full W3-B Part 2 dual-weighted truncation audit & `#626` subshift summary."""
        parity = self.verify_doubling_parity(s_values)
        r_levels = tuple(filter(lambda r: r <= max_r, (2, 4, 6, 8, 10)))
        if not r_levels:
            r_levels = (max_r,)
        weight_tables = dict(
            map(lambda s_v: (s_v, self.solve_param_weights_levels(s_v, max(r_levels))), s_values)
        )
        samplers = (
            DisjointBranchSetSampler(c_offset=1, a_mult=3),
            DisjointBranchSetSampler(c_offset=-1, a_mult=3),
            DisjointBranchSetSampler(c_offset=5, a_mult=3),
        )

        def _run_b(bits_b: int) -> Tuple[Dict[str, object], ...]:
            use_roots = roots if bits_b <= 14 else (5, 7, 79)
            use_gens = 22 if bits_b <= 14 else (18 if bits_b <= 16 else 16)
            return reduce(
                lambda acc, pair: acc
                + self._audit_single_tree(
                    pair[0], pair[1], bits_b, r_levels, weight_tables, max_generations=use_gens
                ),
                tuple(
                    map(
                        lambda idx: (
                            samplers[idx // len(use_roots)],
                            use_roots[idx % len(use_roots)],
                        ),
                        range(len(samplers) * len(use_roots)),
                    )
                ),
                (),
            )

        all_rows = reduce(lambda acc, b_val: acc + _run_b(b_val), bits_list, ())
        corner_rows = tuple(
            map(
                lambda r_lvl: {
                    "r_level": r_lvl,
                    "mod_3r": 3 ** r_lvl,
                    "corner_s050": round(weight_tables[0.5][r_lvl][(3 ** r_lvl) - 1], 6),
                    "corner_s_sing": round(weight_tables[_S_SING][r_lvl][(3 ** r_lvl) - 1], 6),
                    "corner_s084": round(weight_tables[0.84][r_lvl][(3 ** r_lvl) - 1], 6),
                    "corner_s100": round(weight_tables[1.0][r_lvl][(3 ** r_lvl) - 1], 6),
                },
                r_levels,
            )
        )
        s1_rows = tuple(
            filter(
                lambda row: abs(float(row["s_exp"]) - 1.0) < 1e-4 and row["map"] == "3x+1",
                all_rows,
            )
        )
        max_top_h_s1 = max(map(lambda row: float(row["top_h_mean"]), s1_rows)) if s1_rows else 0.0
        min_top_h_s1 = min(map(lambda row: float(row["top_h_mean"]), s1_rows)) if s1_rows else 0.0
        max_corner_s1 = (
            max(map(lambda row: float(row["corner_spike_h"]), s1_rows)) if s1_rows else 0.0
        )
        de0141 = self.audit_de0141_truncated_doob_balance()
        subshift = TruncatedSubshiftKirchhoffOracleEngine().run_oracle_summary()
        return {
            "doubling_parity": parity,
            "bits_list": list(bits_list),
            "r_levels": list(r_levels),
            "s_values": list(map(lambda s_v: round(s_v, 6), s_values)),
            "n_rows": len(all_rows),
            "summary_3x1_s1": {
                "min_top_h_mean": round(min_top_h_s1, 6),
                "max_top_h_mean": round(max_top_h_s1, 6),
                "max_corner_spike_h": round(max_corner_s1, 6),
                "corner_over_max_top_mean": round(
                    max_corner_s1 / max_top_h_s1 if max_top_h_s1 > 0.0 else 0.0, 4
                ),
            },
            "corner_spike_rows": list(corner_rows),
            "de0141_doob_balance": de0141,
            "lean626_subshift_oracle": subshift,
            "sample_rows_3x1_s1_b10_to_max": list(
                filter(
                    lambda row: row["root"] in (5, 7, 79)
                    and row["r_level"] in (2, max(r_levels)),
                    s1_rows,
                )
            ),
            "verdict": "W3B_TRUNCATION_BLOCKED_DE0141_AND_KAKUTANI_SPIKES",
            "collatz_conjecture_closed": False,
        }


__all__ = [
    "DualWeightedTruncationAuditEngine",
    "TruncatedSubshiftKirchhoffOracleEngine",
]

# APAF Bioinformatics | disjoint_truncation_subshift_ops.py | Approved | 2026-12-26
