"""Cross-projection coupling engines for the Adelic Pruned Tree (Gate 6 enforcement).

Implements the two uncharted cross-projection directions from
`ADELIC_PRUNED_TREE_GEOMETRIC_SYNTHESIS_20261220.md`:
1. `TreeBranchingHarmonicCoupler` (pascal_light_cone + archimedean_funnel):
   pruned-fork differential harmonic transfer, `DE-0257` multi-streak re-entry orbit graph vs.
   signed `|mu_B(r)|`, and `0^+` vs. `0^-` vs. matched random null window comparisons.
2. `DynamicalTreeSubspaceCoupler` (projective_unit_hyperplane + ultrametric_cantor_cut +
   archimedean_funnel): shared-prefix sibling hyperplane elimination, coupled sibling-system
   rank/codimension audit over `Q` and `F_101`, and multi-cut adelic lock stratification.
"""

from __future__ import annotations

from abc import abstractmethod
import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import groupby, product
import math
from typing import Dict, Sequence, Tuple

from .adelic_tree_ballot_oracles import (
    ballot_completion_table,
    inv_a_pows,
    run_bugeaud_laurent_ratio_and_run_pair_oracle,
    run_min_loud_path_decomp_and_interval_peeling_oracle,
    run_truncated_adapt_u2_stop_and_variable_r_oracle,
    run_two_adic_laurent_and_unconditional_min_loud_oracle,
)
from .adelic_tree_base import Gate6MultiProjectionOperator
from .adelic_tree_three_adic_oracles import (
    run_adelic_duality_three_adic_bugeaud_laurent_and_high_ray_oracle,
    run_full_dimension_perturbed_ray_and_shell_l2_oracle,
)
from .adelic_tree_universal_gap_oracles import (
    run_universal_gap_and_exponential_density_one_oracle,
)
from .adelic_tree_excursion_oracles import (
    run_zero_dim_spectrum_and_ballot_excursion_oracle,
)
from .adelic_tree_geometry import AdelicPrunedTree, PrunedTreeNode
from .domain_base import (
    rank_q_and_f101 as _rank_q_and_f101,
    word_c_from_bits as _word_c_eval,
)
from .fourier_2adic import interval_fourier_coeff
from .grid2d import LOG2_DIV_LOG3, signed_mod
from .models import ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor
from .post598_pascal_supermartingale import PascalPhysicalSupermartingale
from .post598_workbench_base import NullControlComparator

_ballot_completion_table = ballot_completion_table
_inv_a_pows = inv_a_pows


class CrossProjectionCoupler(Gate6MultiProjectionOperator):
    """Abstract base class enforcing Gate 6 (`>= 2` distinct coupled projections)."""

    _abstract_coupler: bool = True

    @abstractmethod
    def couple(self, tree: AdelicPrunedTree) -> Dict[str, object]:
        """Run coupled cross-projection analysis on `tree` and return structured metrics."""


@dataclass(frozen=True)
class TreeBranchingHarmonicCoupler(CrossProjectionCoupler):
    """Direction 1: couples `pascal_light_cone` with `archimedean_funnel` tree branching."""

    coupled_projections: Tuple[str, ...] = ("pascal_light_cone", "archimedean_funnel")
    _abstract_coupler: bool = False
    pascal_bits: Tuple[int, ...] = (24, 40, 64)
    h_quiet: int = 4
    seed: int = 42

    def pruned_fork_differential_transfer(self, tree: AdelicPrunedTree) -> Dict[str, object]:
        """Certify exact odd-shell energy `odd_e(t) == pruned_forks(t-1) / |leaves_t|^2`."""
        events = tree.prune_events_by_depth()

        def _check_depth(ev: Dict[str, object]) -> Dict[str, object]:
            next_t = int(ev["next_depth"])
            nodes_next = tree.levels[next_t]
            n_leaves = len(nodes_next)
            half_mod = 1 << (next_t - 1)
            z_set = set(map(lambda n: n.coord.z_address, nodes_next))
            # Exact twin-pairing identity: sum_{r odd} |sum_z e(r z/2^t)|^2 / 2^{t-1}
            # equals sum_{a < 2^{t-1}} (1_S(a) - 1_S(a + 2^{t-1}))^2.
            n_pruned = int(ev["pruned_forks"])
            twin_sum = sum(
                map(
                    lambda z_v: 0
                    if ((z_v ^ half_mod) in z_set)
                    else 1,
                    z_set,
                )
            )
            odd_e_twin = float(twin_sum) / float(max(1, n_leaves * n_leaves))
            pred_odd_e = float(n_pruned) / float(max(1, n_leaves * n_leaves))
            viol = 0 if (twin_sum == n_pruned) else 1
            dft_err = 0.0
            if next_t <= 9 and n_leaves > 0:
                mod_t = 1 << next_t
                two_pi_over = 2j * math.pi / float(mod_t)
                odd_rs = tuple(range(1, mod_t, 2))
                z_tuple = tuple(z_set)

                def _sq_mag(r_v: int) -> float:
                    val = sum(map(lambda z_v: cmath.exp(two_pi_over * float((r_v * z_v) % mod_t)), z_tuple))
                    return (val.real * val.real + val.imag * val.imag) / float(n_leaves * n_leaves)

                odd_e_dft = sum(map(_sq_mag, odd_rs)) / float(len(odd_rs))
                dft_err = abs(odd_e_dft - odd_e_twin)
                if dft_err > 1e-10:
                    viol += 1
            return {
                "depth_t": next_t,
                "leaves": n_leaves,
                "pruned_forks": n_pruned,
                "is_pure_free_step": bool(ev["is_pure_free_step"]),
                "odd_shell_energy": round(odd_e_twin, 8),
                "predicted_from_forks": round(pred_odd_e, 8),
                "dft_cross_check_err": dft_err,
                "viol": viol,
            }

        rows = tuple(map(_check_depth, events))
        free_rows = tuple(filter(lambda r: bool(r["is_pure_free_step"]), rows))
        free_max_e = max(map(lambda r: float(r["odd_shell_energy"]), free_rows)) if free_rows else 0.0
        return {
            "exact_viols": sum(map(lambda r: int(r["viol"]), rows)),
            "pure_free_step_count": len(free_rows),
            "pure_free_max_odd_energy": free_max_e,
            "max_dft_cross_check_err": max(map(lambda r: float(r["dft_cross_check_err"]), rows)),
            "depth_rows": rows,
        }

    def multi_streak_reentry_profile(
        self,
        a_val: int = 3,
        c_val: int = 1,
    ) -> Dict[str, object]:
        """Trace `DE-0257` quiet-streak re-entry along `3^{-j} r` vs. `|mu_B(r)| <= U_B^{(2)}(r)`."""
        spm = PascalPhysicalSupermartingale(a_val=a_val, c_val=c_val, p_val=LOG2_DIV_LOG3)
        h_q = max(2, int(self.h_quiet))

        def _streak_stats(b_len: int, r_val: int) -> Tuple[int, int, float, int]:
            n_steps = b_len // 2

            def _is_quiet(j_idx: int) -> int:
                mod = 1 << max(2, b_len - 2 * j_idx)
                u_val = (int(r_val) * c_val * pow(a_val, -j_idx, mod)) % mod
                u_s = signed_mod(u_val, mod)
                lim = 1 << max(0, max(2, b_len - 2 * j_idx) - h_q)
                return 1 if abs(u_s) < lim else 0

            flags = tuple(map(_is_quiet, range(max(1, n_steps))))
            runs = tuple(map(lambda kg: (kg[0], len(tuple(kg[1]))), groupby(flags)))
            q_streaks = sum(map(lambda rl: 1 if rl[0] == 1 else 0, runs))
            l_gaps = sum(map(lambda rl: 1 if rl[0] == 0 else 0, runs))
            res = spm.eval_exact_and_ub(b_len, 2, r_val)
            mu_abs = float(res["mu_abs"])
            u_ub = float(res["u_ub"])
            ratio = (mu_abs / u_ub) if (u_ub > 1e-300 and a_val == 3 and c_val == 1) else 0.0
            return (q_streaks, l_gaps, ratio, int(res["viol"]))

        def _for_b(b_len: int) -> Dict[str, object]:
            k_lin = max(2, int(math.floor(0.06 * float(b_len))) + 1)
            r_hi = min(32, 1 << k_lin)
            odd_rs = tuple(range(1, r_hi, 2))
            stats = tuple(map(lambda r_v: _streak_stats(b_len, r_v), odd_rs))
            q_vals = tuple(map(lambda s: s[0], stats))
            l_vals = tuple(map(lambda s: s[1], stats))
            ratios = tuple(map(lambda s: s[2], stats))
            viols = sum(map(lambda s: s[3], stats))
            return {
                "B": b_len,
                "k_eff": k_lin,
                "n_odd_r": len(odd_rs),
                "max_quiet_streaks": max(q_vals) if q_vals else 0,
                "mean_quiet_streaks": round(sum(q_vals) / float(max(1, len(q_vals))), 4),
                "mean_loud_gaps": round(sum(l_vals) / float(max(1, len(l_vals))), 4),
                "mean_signed_over_u2": round(sum(ratios) / float(max(1, len(ratios))), 6),
                "max_signed_over_u2": round(max(ratios), 6) if ratios else 0.0,
                "viol": viols,
            }

        b_rows = tuple(map(_for_b, self.pascal_bits))
        return {
            "h_quiet": h_q,
            "exact_viols": sum(map(lambda r: int(r["viol"]), b_rows)),
            "scale_rows": b_rows,
        }

    def signed_null_window_comparison(self, tree: AdelicPrunedTree) -> Dict[str, object]:
        """Compare signed low-frequency window sum across `0^+`, `0^-`, and matched random odds."""
        eff_l = min(tree.horizon_l, 12)
        sub_tree = tree if eff_l == tree.horizon_l else AdelicPrunedTree.build(eff_l, tree.a_val, tree.c_val)
        z_pos = tuple(sorted(map(lambda n: n.coord.z_address, sub_tree.leaves)))
        mod_l = 1 << eff_l
        k_win = max(2, eff_l // 3)
        width = 1 << (eff_l - k_win)
        odd_rs = tuple(range(1, 1 << k_win, 2))
        two_pi_over = 2j * math.pi / float(mod_l)
        i_coeffs = tuple(map(lambda r_v: interval_fourier_coeff(mod_l, 0, width, r_v), odd_rs))

        def _signed_window_stat(residues: Tuple[int, ...], _l: int) -> float:
            n_r = float(max(1, len(residues)))

            def _term(ri: Tuple[int, complex]) -> float:
                r_v, i_hat = ri
                nu_hat = sum(
                    map(lambda z_v: cmath.exp(two_pi_over * float((r_v * z_v) % mod_l)), residues)
                ) / n_r
                return (i_hat * nu_hat).real

            return float(sum(map(_term, zip(odd_rs, i_coeffs))))

        comp = NullControlComparator(seed=self.seed).compare_scalar_statistic(
            eff_l, _signed_window_stat, z_plus_one=z_pos
        )
        comp["k_window"] = float(k_win)
        return comp

    def exact_ballot_pruned_fourier_and_adaptive_v2(
        self,
        horizon_l: int,
        r_val: int,
    ) -> Dict[str, object]:
        """Compute exact `O(L^2)` pruned-tree Fourier transform & adaptive `Delta in {2,3,4}` `V_L`."""
        eff_l = max(4, int(horizon_l))
        r_int = int(r_val)
        d_tbl = _ballot_completion_table(eff_l)
        pow3 = tuple(map(lambda k_v: 3 ** k_v, range(eff_l + 4)))

        def _check_ratio_at_t(t_v: int) -> int:
            row = d_tbl[t_v]
            return sum(
                map(
                    lambda kv: 1 if ((kv[0] + 1) in row and row[kv[0] + 1] > 8 * kv[1]) else 0,
                    row.items(),
                )
            )

        ratio_viols = sum(map(_check_ratio_at_t, range(eff_l + 1)))

        f_init: Dict[int, complex] = dict(map(lambda m_v: (m_v, 1.0 + 0.0j), d_tbl[eff_l].keys()))

        def _f_step(cur_f: Dict[int, complex], t_v: int) -> Dict[int, complex]:
            n_rem = eff_l - t_v
            mod_val = 1 << n_rem
            inv3_p = _inv_a_pows(3, mod_val, t_v + 2)
            two_pi = -2j * math.pi / float(mod_val)
            d_nxt = d_tbl[t_v + 1]

            def _node(mc: Tuple[int, int]) -> Tuple[int, complex]:
                m_v, cnt = mc
                val = 0.0 + 0.0j
                if m_v in d_nxt:
                    val += (float(d_nxt[m_v]) / float(cnt)) * cur_f[m_v]
                if (m_v + 1) in d_nxt:
                    u_v = (r_int * inv3_p[m_v + 1]) % mod_val
                    val += (float(d_nxt[m_v + 1]) / float(cnt)) * cmath.exp(two_pi * float(u_v)) * cur_f[m_v + 1]
                return (m_v, val)

            return dict(map(_node, d_tbl[t_v].items()))

        f_final = reduce(_f_step, range(eff_l - 1, -1, -1), f_init)
        nu_abs = abs(f_final[0])

        def _v_step(
            state: Tuple[Tuple[Dict[int, float], ...], int, float],
            t_v: int,
        ) -> Tuple[Tuple[Dict[int, float], ...], int, float]:
            v_tail, b_viols, p01_min = state
            d_cur = d_tbl[t_v]

            def _eval_node(mc: Tuple[int, int]) -> Tuple[int, float, int, float]:
                m_v, cnt = mc
                if t_v + 4 > eff_l:
                    return (m_v, 1.0, 0, 1.0)
                b_val = 0 if pow3[m_v] > (1 << (t_v + 1)) else (1 if pow3[m_v + 1] > (1 << (t_v + 2)) else 2)
                t1, m1 = t_v + b_val, m_v + b_val
                t2 = t1 + 2
                ok_forced = (d_tbl[t1].get(m1, 0) == cnt) and (pow3[m1] > (1 << (t1 + 1)))
                d00 = d_tbl[t2].get(m1, 0)
                d01 = d_tbl[t2].get(m1 + 1, 0)
                d11 = d_tbl[t2].get(m1 + 2, 0)
                ok_split = (d00 + 2 * d01 + d11) == cnt
                p01 = float(d01) / float(cnt)
                n_eff = eff_l - t1
                mod_eff = 1 << n_eff
                u_v = (r_int * pow(3, -(m1 + 1), mod_eff)) % mod_eff
                c_val = abs(math.cos(math.pi * float(u_v) / float(mod_eff)))
                v_t2 = v_tail[t2 - t_v - 1]
                val = (
                    (float(d00) / float(cnt)) * v_t2.get(m1, 0.0)
                    + (2.0 * p01 * c_val) * v_t2[m1 + 1]
                    + (float(d11) / float(cnt)) * v_t2[m1 + 2]
                )
                return (m_v, val, 0 if (ok_forced and ok_split) else 1, p01)

            evals = tuple(map(_eval_node, d_cur.items()))
            v_cur = dict(map(lambda e: (e[0], e[1]), evals))
            bv_new = b_viols + sum(map(lambda e: e[2], evals))
            pmin_new = min((p01_min,) + tuple(map(lambda e: e[3], evals)))
            return ((v_cur,) + v_tail, bv_new, pmin_new)

        init_v = ((dict(map(lambda m_v: (m_v, 1.0), d_tbl[eff_l].keys())),), 0, 1.0)
        v_all, b_viols_tot, min_p01 = reduce(_v_step, range(eff_l - 1, -1, -1), init_v)
        v_adapt = float(v_all[0][0])
        bound_viol = 0 if (nu_abs <= v_adapt + 1e-12) else 1
        p01_viol = 0 if (min_p01 >= (1.0 / 11.0) - 1e-12) else 1
        return {
            "horizon_l": eff_l,
            "r_val": r_int,
            "ballot_count": int(d_tbl[0][0]),
            "nu_value": f_final[0],
            "nu_abs": float(nu_abs),
            "v_adapt": float(v_adapt),
            "min_p01": float(min_p01),
            "ratio_viols": int(ratio_viols),
            "b_viols": int(b_viols_tot),
            "p01_floor_viols": int(p01_viol),
            "bound_viols": int(bound_viol),
            "exact_viols": int(ratio_viols + b_viols_tot + p01_viol + bound_viol),
        }

    def verify_pruned_tree_derivative_and_free_annihilation(
        self,
        tree: AdelicPrunedTree,
    ) -> Dict[str, object]:
        """Verify the exact depth-`t` pruned-tree derivative law & pure-free odd-shell zeroing."""
        eff_l = tree.horizon_l
        leaves = tree.leaves
        n_leaves = len(leaves)
        mod_l = 1 << eff_l
        d_tbl = _ballot_completion_table(eff_l)
        two_pi_l = 2j * math.pi / float(mod_l)

        def _check_t(t_v: int) -> Tuple[float, int]:
            scale = 1 << (eff_l - t_v)
            r_odd = 1
            r_full = scale * r_odd
            direct = (
                sum(
                    map(
                        lambda n: cmath.exp(two_pi_l * float((r_full * n.coord.z_address) % mod_l)),
                        leaves,
                    )
                )
                / float(n_leaves)
            )
            dp_t = d_tbl[t_v]
            mod_t = 1 << t_v
            two_pi_t = 2j * math.pi / float(mod_t)
            deriv = (
                sum(
                    map(
                        lambda n: float(dp_t.get(n.coord.odd_steps_m + 1, 0) - dp_t.get(n.coord.odd_steps_m, 0))
                        * (-1.0 if (n.coord.x_state & 1) == 0 else 1.0)
                        * cmath.exp(two_pi_t * float((r_odd * n.coord.z_address) % mod_t)),
                        tree.levels[t_v - 1],
                    )
                )
                / float(n_leaves)
            )
            err = abs(direct - deriv)
            return (err, 0 if err < 1e-12 else 1)

        t_rows = tuple(map(_check_t, range(1, eff_l + 1)))
        max_err = max(map(lambda r: r[0], t_rows)) if t_rows else 0.0
        deriv_viols = sum(map(lambda r: r[1], t_rows))
        log2_3 = math.log2(3.0)
        is_free_l = (
            int(math.floor(float(eff_l) / log2_3)) + 1
            == int(math.floor(float(eff_l - 1) / log2_3)) + 1
        )
        free_odd_max = 0.0
        free_viols = 0
        if is_free_l:
            sample_odds = tuple(filter(lambda rv: rv < mod_l, (1, 3, 5, 7, 9)))

            def _odd_abs(r_v: int) -> float:
                return abs(
                    sum(
                        map(
                            lambda n: cmath.exp(two_pi_l * float((r_v * n.coord.z_address) % mod_l)),
                            leaves,
                        )
                    )
                    / float(n_leaves)
                )

            free_odd_max = max(map(_odd_abs, sample_odds)) if sample_odds else 0.0
            free_viols = 0 if free_odd_max < 1e-12 else 1

        return {
            "horizon_l": eff_l,
            "leaf_count": n_leaves,
            "is_pure_free_depth": bool(is_free_l),
            "max_deriv_err": float(max_err),
            "free_odd_max_abs": float(free_odd_max),
            "exact_viols": int(deriv_viols + free_viols),
        }

    def verify_adaptive_h7_forcing_oracle(
        self,
        n_children: Tuple[int, ...] = (9, 10, 11),
    ) -> Dict[str, object]:
        """Exhaustively verify `h = 7` adaptive integer forcing (`97 < 128`) & `#602` scaling."""

        def _check_triple(triple: Tuple[int, int, int]) -> Tuple[int, int]:
            n_chi, dn, dj = triple
            if dj > dn:
                return (0, 0)
            mod_c = 1 << n_chi
            lim_c = 1 << (n_chi - 7)
            lim_p = 1 << (n_chi + dn - 7)
            pow3 = 3 ** dj
            inv3_dj = pow(pow3, -1, mod_c)
            b0_vals = tuple(range(-lim_p + 1, lim_p, 2))

            def _check_b0(b0: int) -> Tuple[int, int]:
                b1 = signed_mod((b0 * inv3_dj) % mod_c, mod_c)
                if abs(b1) < lim_c:
                    return (1, 0 if (b0 == pow3 * b1) else 1)
                return (0, 0)

            res = tuple(map(_check_b0, b0_vals))
            return (sum(map(lambda t: t[0], res)), sum(map(lambda t: t[1], res)))

        triples = tuple(product(n_children, (2, 3, 4), (0, 1, 2, 3, 4)))
        h7_rows = tuple(map(_check_triple, triples))
        h7_checked = sum(map(lambda t: t[0], h7_rows))
        h7_viols = sum(map(lambda t: t[1], h7_rows))

        def _check_tree_l(h_len: int) -> Tuple[float, int]:
            tr = AdelicPrunedTree.build(h_len, 3, 1)
            mod_l = 1 << h_len
            n_l = len(tr.leaves)
            two_pi = 2j * math.pi / float(mod_l)
            rs = tuple(filter(lambda r_v: r_v < mod_l, (1, 3, 5, 7, 9)))

            def _one_r(r_v: int) -> Tuple[float, int]:
                dp_res = self.exact_ballot_pruned_fourier_and_adaptive_v2(h_len, r_v)
                direct = (
                    sum(
                        map(
                            lambda n: cmath.exp(two_pi * float((r_v * n.coord.z_address) % mod_l)),
                            tr.leaves,
                        )
                    )
                    / float(n_l)
                )
                err = abs(direct - dp_res["nu_value"])
                viol = int(dp_res["exact_viols"]) + (0 if err < 1e-12 else 1)
                return (err, viol)

            r_res = tuple(map(_one_r, rs))
            return (max(map(lambda x: x[0], r_res)), sum(map(lambda x: x[1], r_res)))

        tree_res = tuple(map(_check_tree_l, (8, 9, 10, 11, 12)))
        scale_res = tuple(
            map(
                lambda lr: self.exact_ballot_pruned_fourier_and_adaptive_v2(lr[0], lr[1]),
                ((20, 1), (40, 3), (60, 1), (100, 5)),
            )
        )
        max_dp_err = max(map(lambda x: x[0], tree_res))
        tot_viols = (
            h7_viols
            + sum(map(lambda x: x[1], tree_res))
            + sum(map(lambda d: int(d["exact_viols"]), scale_res))
        )
        return {
            "h7_checked": int(h7_checked),
            "h7_viols": int(h7_viols),
            "max_tree_dp_err": float(max_dp_err),
            "min_p01_scaled": float(min(map(lambda d: float(d["min_p01"]), scale_res))),
            "exact_viols": int(tot_viols),
        }

    def verify_truncated_adapt_u2_stop_and_variable_r_subspace_oracle(
        self,
        u2_horizons: Tuple[int, ...] = (40, 60, 80, 100),
        band_horizons: Tuple[int, ...] = (60, 100, 140),
        delta: float = 0.06,
    ) -> Dict[str, object]:
        """Verify `#603` truncated `ballotAdaptU2Stop` & `N = 2` variable-`r` band exclusions."""
        return run_truncated_adapt_u2_stop_and_variable_r_oracle(
            nu_abs_fn=lambda h_len, r_v: float(
                self.exact_ballot_pruned_fourier_and_adaptive_v2(h_len, r_v)["nu_abs"]
            ),
            u2_horizons=u2_horizons,
            band_horizons=band_horizons,
            delta=delta,
        )

    def verify_min_loud_path_decomp_and_interval_peeling_oracle(
        self,
        horizons: Tuple[int, ...] = (60, 100, 140),
        deltas: Tuple[float, ...] = (0.06, 0.25, 0.45),
        peel_trials: int = 200,
    ) -> Dict[str, object]:
        """Verify `#604` `minLoud` supermartingale, quiet-streak decomp, & interval peeling."""
        return run_min_loud_path_decomp_and_interval_peeling_oracle(
            horizons=horizons,
            deltas=deltas,
            peel_trials=peel_trials,
            seed=self.seed,
        )

    def verify_two_adic_laurent_and_unconditional_equidistribution_oracle(
        self,
        horizons_min_loud: Tuple[int, ...] = (60, 100, 140),
        param_hs: Tuple[int, ...] = (1, 10, 100),
        param_es: Tuple[int, ...] = (10**8, 10**15),
        disc_horizons: Tuple[int, ...] = (8, 10, 12),
    ) -> Dict[str, object]:
        """Verify `#605` unconditional `2`-adic two-log, `minLoud`, & trapezoid discrepancy oracles."""
        return run_two_adic_laurent_and_unconditional_min_loud_oracle(
            horizons_min_loud=horizons_min_loud,
            param_hs=param_hs,
            param_es=param_es,
            disc_horizons=disc_horizons,
        )

    def verify_bugeaud_laurent_linear_delta_and_run_pair_oracle(
        self,
        horizons_min_loud: Tuple[int, ...] = (60, 100, 140),
        param_hs: Tuple[int, ...] = (1, 10, 100),
        param_es: Tuple[int, ...] = (10**4, 10**8, 10**15),
        champions: Tuple[int, ...] = (27, 703, 10087, 35655, 270271),
        orbit_horizon: int = 80,
    ) -> Dict[str, object]:
        """Verify `#606` Bugeaud-Laurent `C_BL = 345,600`, `minLoud` ratio, & run-pair contraction."""
        return run_bugeaud_laurent_ratio_and_run_pair_oracle(
            horizons_min_loud=horizons_min_loud,
            param_hs=param_hs,
            param_es=param_es,
            champions=champions,
            orbit_horizon=orbit_horizon,
        )

    def verify_adelic_duality_and_high_ray_oracle(
        self,
        duality_horizons: Tuple[int, ...] = (8, 10, 12),
        param_hs: Tuple[int, ...] = (1, 10, 100),
        param_es: Tuple[int, ...] = (10**4, 10**8, 10**15),
        high_ray_horizon: int = 120,
    ) -> Dict[str, object]:
        """Verify `#607` adelic duality, `C_BL3 = 345,600`, `h_3 = 5` forcing, & high-ray collapse."""
        return run_adelic_duality_three_adic_bugeaud_laurent_and_high_ray_oracle(
            duality_horizons=duality_horizons,
            param_hs=param_hs,
            param_es=param_es,
            high_ray_horizon=high_ray_horizon,
        )

    def verify_full_dimension_perturbed_ray_and_shell_l2_oracle(
        self,
        shell_horizons: Tuple[int, ...] = (10, 12, 14, 15),
        raney_max_l: int = 18,
        slack_horizons: Tuple[int, ...] = (40, 80, 120),
        split_horizons: Tuple[Tuple[int, int], ...] = ((10, 3), (12, 4), (14, 5)),
        scaled_horizons: Tuple[int, ...] = (120, 160),
    ) -> Dict[str, object]:
        """Verify `#608` shell `L^2` Parseval, Raney/slack tail, & full-dimension perturbed rays."""
        return run_full_dimension_perturbed_ray_and_shell_l2_oracle(
            shell_horizons=shell_horizons,
            raney_max_l=raney_max_l,
            slack_horizons=slack_horizons,
            split_horizons=split_horizons,
            scaled_horizons=scaled_horizons,
        )

    def verify_universal_gap_and_exponential_density_one_oracle(
        self,
        max_bias_l: int = 25,
        max_nu_l: int = 10,
        max_sturmian_l: int = 400,
        decode_horizons: Tuple[int, ...] = (10, 12, 13),
    ) -> Dict[str, object]:
        """Verify `#609` universal `7/8` gap, top-2 Mellin vanishing, & density-1 decay oracle."""
        return run_universal_gap_and_exponential_density_one_oracle(
            max_bias_l=max_bias_l,
            max_nu_l=max_nu_l,
            max_sturmian_l=max_sturmian_l,
            decode_horizons=decode_horizons,
        )

    def verify_zero_dim_spectrum_and_ballot_excursion_oracle(self) -> Dict[str, object]:
        """Verify `#610` zero-dim spectrum, martingale barrier, ballot order, & boundary rigidity."""
        return run_zero_dim_spectrum_and_ballot_excursion_oracle()

    def couple(self, tree: AdelicPrunedTree) -> Dict[str, object]:
        fork_res = self.pruned_fork_differential_transfer(tree)
        reentry_res = self.multi_streak_reentry_profile(tree.a_val, tree.c_val)
        null_res = self.signed_null_window_comparison(tree)
        total_viols = int(fork_res["exact_viols"]) + int(reentry_res["exact_viols"])
        return {
            "coupler": "TreeBranchingHarmonicCoupler",
            "coupled_projections": self.coupled_projections,
            "exact_viols": total_viols,
            "pruned_fork_transfer": fork_res,
            "multi_streak_reentry": reentry_res,
            "signed_null_comparison": null_res,
        }


@dataclass(frozen=True)
class DynamicalTreeSubspaceCoupler(CrossProjectionCoupler):
    """Direction 2: couples `projective_unit_hyperplane`, `ultrametric_cantor_cut`, & `archimedean_funnel`."""

    coupled_projections: Tuple[str, ...] = (
        "projective_unit_hyperplane",
        "ultrametric_cantor_cut",
        "archimedean_funnel",
    )
    _abstract_coupler: bool = False
    max_pairs_per_cut: int = 24
    orbit_steps: int = 120

    def shared_prefix_sibling_elimination(
        self,
        tree: AdelicPrunedTree,
    ) -> Dict[str, object]:
        """Verify exact shared-prefix `3`-adic/`2`-adic sibling hyperplane elimination."""
        l_len = tree.horizon_l
        a_v = tree.a_val
        c_v = tree.c_val
        t_cuts = tuple(sorted(set((max(2, l_len // 3), max(2, l_len // 2)))))

        def _audit_cut(t_cut: int) -> Dict[str, object]:
            pairs = tree.sibling_pairs_at_depth(t_cut, max_pairs=self.max_pairs_per_cut)
            pow2_t = 1 << t_cut

            def _check_pair(pair: Tuple[PrunedTreeNode, PrunedTreeNode]) -> Tuple[int, int]:
                n0, n1 = pair
                c0, c1 = n0.coord, n1.coord
                u_bits = c0.word_bits[:t_cut]
                u_same = u_bits == c1.word_bits[:t_cut]
                m_u = sum(u_bits)
                wc_u = _word_c_eval(u_bits, a_v)
                v0_bits = c0.word_bits[t_cut:]
                v1_bits = c1.word_bits[t_cut:]
                m_v0, m_v1 = sum(v0_bits), sum(v1_bits)
                wc_v0 = _word_c_eval(v0_bits, a_v)
                wc_v1 = _word_c_eval(v1_bits, a_v)
                # Exact shared-prefix cancellation identity:
                # wc(uv1) - wc(uv0) - (a^{m_v1} - a^{m_v0}) * wc(u) == 2^t * (wc(v1) - wc(v0)).
                lhs = (c1.word_c - c0.word_c) - ((a_v ** m_v1) - (a_v ** m_v0)) * wc_u
                rhs = pow2_t * (wc_v1 - wc_v0)
                z_cong = ((c1.z_address - c0.z_address) % pow2_t) == 0
                pow_au = a_v ** m_u
                r3_same = (
                    ((c_v * pow(2, -t_cut, pow_au) * wc_u) % pow_au)
                    == ((c_v * pow(2, -t_cut, pow_au) * _word_c_eval(c1.word_bits[:t_cut], a_v)) % pow_au)
                    if m_u > 0
                    else True
                )
                ok = u_same and (lhs == rhs) and z_cong and r3_same
                eq_pop = 1 if (m_v0 == m_v1) else 0
                return (0 if ok else 1, eq_pop)

            res = tuple(map(_check_pair, pairs))
            return {
                "cut_depth_t": t_cut,
                "sibling_pairs_checked": len(pairs),
                "equal_popcount_pairs": sum(map(lambda r: r[1], res)),
                "exact_viols": sum(map(lambda r: r[0], res)),
            }

        cut_rows = tuple(map(_audit_cut, t_cuts))
        return {
            "exact_viols": sum(map(lambda r: int(r["exact_viols"]), cut_rows)),
            "cut_rows": cut_rows,
        }

    def coupled_sibling_system_rank(
        self,
        horizon_l: int,
        foil_specs: Tuple[Tuple[str, int, int], ...] = (
            ("3x+1", 3, 1),
            ("3x-1", 3, -1),
            ("3x+5", 3, 5),
            ("5x+1", 5, 1),
        ),
    ) -> Tuple[Dict[str, object], ...]:
        """Measure coupled sibling-tail + balance incidence matrix rank over `Q` & `F_101`."""
        eff_l = max(6, min(14, int(horizon_l)))
        t_cut = max(2, eff_l // 2)
        tail_len = eff_l - t_cut

        def _for_spec(spec: Tuple[str, int, int]) -> Dict[str, object]:
            label, a_v, c_v = spec
            t_cur = AdelicPrunedTree.build(eff_l, a_v, c_v)
            pairs = t_cur.sibling_pairs_at_depth(t_cut, max_pairs=self.max_pairs_per_cut)
            # Each row encodes the signed sibling tail-difference vector (v1 - v0) plus
            # Pillar-4-style balance difference (sum(v1) - sum(v0)) and delta_m parity slot.
            def _pair_row(pair: Tuple[PrunedTreeNode, PrunedTreeNode]) -> Tuple[int, ...]:
                v0 = pair[0].coord.word_bits[t_cut:]
                v1 = pair[1].coord.word_bits[t_cut:]
                diff = tuple(map(lambda xy: int(xy[1]) - int(xy[0]), zip(v0, v1)))
                bal_diff = sum(v1) - sum(v0)
                return diff + (bal_diff,)

            rows = tuple(map(_pair_row, pairs))
            n_cols = tail_len + 1
            rk_q, rk_f101, backend = _rank_q_and_f101(rows, n_cols)
            max_rk = min(len(rows), n_cols)
            return {
                "label": label,
                "a_val": a_v,
                "c_val": c_v,
                "horizon_l": eff_l,
                "cut_depth_t": t_cut,
                "sibling_rows": len(rows),
                "cols": n_cols,
                "rank_q": rk_q,
                "rank_f101": rk_f101,
                "rank_deficit": max_rk - rk_q,
                "rank_over_max": round(float(rk_q) / float(max(1, max_rk)), 4),
                "backend": backend,
            }

        return tuple(map(_for_spec, foil_specs))

    def multi_cut_adelic_lock_stratification(self, tree: AdelicPrunedTree) -> Dict[str, object]:
        """Evaluate two-cut `(r_3, r_2)` adelic lock collisions stratified by `h_min = 2`."""
        l_len = tree.horizon_l
        t1 = max(2, l_len // 3)
        t2 = max(t1 + 1, (2 * l_len) // 3)
        leaves = tree.leaves
        sm = ShortcutMap(tree.a_val, tree.c_val)

        def _leaf_sig(node: PrunedTreeNode) -> Tuple[Tuple[int, int], bool, float]:
            bits = node.coord.word_bits
            u1 = bits[:t1]
            m1 = sum(u1)
            wc1 = _word_c_eval(u1, tree.a_val)
            pow_a1 = tree.a_val ** m1
            r3_1 = (tree.c_val * pow(2, -t1, pow_a1) * wc1) % pow_a1 if m1 > 0 else 0
            u2 = bits[t2:]
            m2 = sum(u2)
            wc2 = _word_c_eval(u2, tree.a_val)
            tail_len = l_len - t2
            mod2_2 = 1 << tail_len
            r2_2 = (-tree.c_val * pow(tree.a_val, -m2, mod2_2) * wc2) % mod2_2 if tail_len > 0 else 0
            is_h2 = False
            r_le2 = 0.0
            if node.coord.is_aperiodic and node.coord.z_address > 0:
                chain = RunPairChainExtractor.extract(sm.orbit(node.coord.z_address, min(60, self.orbit_steps)))
                is_h2 = chain.h_min == 2
                r_le2 = chain.atomic_r_le2_fraction
            return ((r3_1, r2_2), is_h2, r_le2)

        sample_leaves = leaves[:128]
        sigs = tuple(map(_leaf_sig, sample_leaves))
        unique_keys = len(set(map(lambda s: s[0], sigs)))
        coll_cnt = len(sigs) - unique_keys
        h2_cnt = sum(map(lambda s: 1 if s[1] else 0, sigs))
        mean_r_le2 = sum(map(lambda s: s[2], sigs)) / float(max(1, len(sigs)))
        return {
            "cut_t1": t1,
            "cut_t2": t2,
            "leaves_sampled": len(sigs),
            "unique_two_cut_keys": unique_keys,
            "collision_count": coll_cnt,
            "hmin2_count": h2_cnt,
            "hmin2_fraction": round(float(h2_cnt) / float(max(1, len(sigs))), 4),
            "mean_atomic_r_le2_fraction": round(mean_r_le2, 4),
        }

    def couple(self, tree: AdelicPrunedTree) -> Dict[str, object]:
        sib_res = self.shared_prefix_sibling_elimination(tree)
        rank_rows = self.coupled_sibling_system_rank(tree.horizon_l)
        lock_res = self.multi_cut_adelic_lock_stratification(tree)
        return {
            "coupler": "DynamicalTreeSubspaceCoupler",
            "coupled_projections": self.coupled_projections,
            "exact_viols": int(sib_res["exact_viols"]),
            "sibling_prefix_elimination": sib_res,
            "coupled_rank_rows": rank_rows,
            "multi_cut_lock": lock_res,
        }


__all__ = [
    "CrossProjectionCoupler",
    "DynamicalTreeSubspaceCoupler",
    "TreeBranchingHarmonicCoupler",
]

# APAF Bioinformatics | adelic_tree_cross_projections.py | Approved | 2026-12-20
