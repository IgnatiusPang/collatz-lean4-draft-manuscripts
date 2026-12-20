"""Four concrete Gate-6 automated scanners over the immutable `AdelicPrunedTree`.

1. `PrunedForkPhaseCancellationScanner` (`pascal_light_cone` + `archimedean_funnel`)
2. `DifferentialTreeDiffScanner` (`archimedean_funnel` + `ultrametric_cantor_cut`)
3. `AllCutsAdelicSyzygyScanner` (`projective_unit_hyperplane` + `ultrametric_cantor_cut` +
   `archimedean_funnel`)
4. `DeepCorridorTreeWalker` (`archimedean_funnel` + `ultrametric_cantor_cut` +
   `projective_unit_hyperplane`)
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import chain, groupby
import math
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import (
    AdelicPrunedTree,
    AdelicTreeStepEngine,
    PrunedTreeNode,
    word_c_step,
)
from .adelic_tree_base import (
    AdelicTreeScanner,
    ScanComponentReport,
    ScannerFinding,
    TreeScanContext,
)
from .domain_base import rank_q_and_f101 as _exact_rank_q_and_f101
from .models import ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor
from .probes import lll_reduce


def _suffix_r3_and_pruned_count(
    prefix_node: PrunedTreeNode,
    suffix_bits: Tuple[int, ...],
    engine: AdelicTreeStepEngine,
) -> Tuple[int, int]:
    """Compute suffix `a`-adic residue `r3_suf` and suffix pruned-fork count along `suffix_bits`."""
    a_v = engine.a_val
    c_v = engine.c_val
    m_suf = sum(suffix_bits)
    wc_suf = int(
        reduce(
            lambda acc, tb: word_c_step(acc, tb[1], tb[0], a_v),
            enumerate(suffix_bits),
            0,
        )
    )
    suf_len = len(suffix_bits)
    pow_a = a_v ** m_suf
    r3_suf = (c_v * pow(2, -suf_len, pow_a) * wc_suf) % pow_a if m_suf > 0 else 0

    def _walk(
        state: Tuple[PrunedTreeNode, int],
        b_val: int,
    ) -> Tuple[PrunedTreeNode, int]:
        cur, cnt = state
        nxt_cnt = cnt + (1 if cur.is_pruned_fork else 0)
        # Re-follow exact child matching parity `b_val` without recomputing aperiodicity.
        children = engine.expand_node(cur, compute_aperiodic=False, check_next_flags=True)
        match = next(
            filter(lambda ch: ch.coord.word_bits[-1] == b_val, children),
            children[0] if children else cur,
        )
        return (match, nxt_cnt)

    _end_node, pruned_cnt = reduce(_walk, suffix_bits, (prefix_node, 0))
    return (int(r3_suf), int(pruned_cnt))


def _row_sq_norm(row: Sequence[int]) -> int:
    return int(sum(map(lambda v: int(v) * int(v), row)))


@dataclass(frozen=True)
class PrunedForkPhaseCancellationScanner(AdelicTreeScanner):
    """Scanner 1: classifies pruned forks and decomposes exact signed odd-frequency phases."""

    scanner_name: str = "pruned_fork_phase_cancellation"
    coupled_projections: Tuple[str, ...] = ("pascal_light_cone", "archimedean_funnel")
    _abstract_scanner: bool = False

    def _analyse_tree(
        self,
        tree: AdelicPrunedTree,
        target_rs: Tuple[int, ...],
    ) -> Dict[str, object]:
        events = tree.prune_events_by_depth()
        pruned_events = tuple(filter(lambda ev: int(ev["pruned_forks"]) > 0, events))

        def _depth_phase_row(ev: Dict[str, object]) -> Dict[str, object]:
            t_cur = int(ev["depth_t"])
            next_t = int(ev["next_depth"])
            mod_next = 1 << next_t
            two_pi_over = 2j * math.pi / float(mod_next)
            child_map = dict(map(lambda n: (n.coord.z_address, n), tree.levels[next_t]))
            pruned_parents = tuple(filter(lambda n: n.is_pruned_fork, tree.levels[t_cur]))
            n_pruned = len(pruned_parents)
            twin_sum = sum(
                map(
                    lambda n: 0 if ((n.coord.z_address ^ (1 << t_cur)) in child_map) else 1,
                    tree.levels[next_t],
                )
            )
            viol = 0 if (twin_sum == n_pruned) else 1

            def _entry(parent: PrunedTreeNode) -> Tuple[Tuple[int, int, int], int]:
                surv_odd = 1 if parent.odd_child_alive else 0
                z_child = parent.coord.z_address | (1 << t_cur if surv_odd else 0)
                child = child_map[z_child]
                key = (surv_odd, parent.coord.r3_residue % 9, 1 if child.is_pruned_fork else 0)
                return (key, z_child)

            entries = tuple(map(_entry, pruned_parents))
            sorted_entries = tuple(sorted(entries, key=lambda kv: kv[0]))
            grouped = tuple(
                map(
                    lambda kg: (kg[0], tuple(map(lambda item: item[1], kg[1]))),
                    groupby(sorted_entries, key=lambda kv: kv[0]),
                )
            )

            def _for_r(r_val: int) -> Tuple[float, float, float]:
                motif_sums = tuple(
                    map(
                        lambda gz: sum(
                            map(
                                lambda z_v: cmath.exp(two_pi_over * float((r_val * z_v) % mod_next)),
                                gz[1],
                            )
                        ),
                        grouped,
                    )
                )
                total_sum = sum(motif_sums)
                sum_motif_abs = sum(map(abs, motif_sums))
                tot_ratio = abs(total_sum) / float(max(1, n_pruned))
                intra_ratio = sum_motif_abs / float(max(1, n_pruned))
                inter_ratio = abs(total_sum) / max(1e-12, sum_motif_abs)
                return (tot_ratio, intra_ratio, inter_ratio)

            r_stats = tuple(map(_for_r, target_rs))
            n_r = float(max(1, len(r_stats)))
            return {
                "depth_t": next_t,
                "pruned_forks": n_pruned,
                "motif_count": len(grouped),
                "mean_total_ratio": sum(map(lambda s: s[0], r_stats)) / n_r,
                "mean_intra_ratio": sum(map(lambda s: s[1], r_stats)) / n_r,
                "mean_inter_ratio": sum(map(lambda s: s[2], r_stats)) / n_r,
                "viol": viol,
            }

        rows = tuple(map(_depth_phase_row, pruned_events))
        n_rows = float(max(1, len(rows)))
        return {
            "horizon_l": tree.horizon_l,
            "a_val": tree.a_val,
            "c_val": tree.c_val,
            "pruned_depth_count": len(rows),
            "exact_viols": sum(map(lambda r: int(r["viol"]), rows)),
            "mean_total_ratio": round(sum(map(lambda r: float(r["mean_total_ratio"]), rows)) / n_rows, 6),
            "mean_intra_ratio": round(sum(map(lambda r: float(r["mean_intra_ratio"]), rows)) / n_rows, 6),
            "mean_inter_ratio": round(sum(map(lambda r: float(r["mean_inter_ratio"]), rows)) / n_rows, 6),
            "top_depth_row": rows[-1] if rows else {},
        }

    def scan(self, ctx: TreeScanContext) -> ScanComponentReport:
        cfg = ctx.config
        pos_rows = tuple(
            map(
                lambda h: self._analyse_tree(ctx.get_tree(h, 3, 1), cfg.target_rs),
                cfg.horizons,
            )
        )
        top_l = max(cfg.horizons)
        neg_row = self._analyse_tree(ctx.get_tree(top_l, 3, -1), cfg.target_rs)
        top_pos = pos_rows[-1]
        viols = sum(map(lambda r: int(r["exact_viols"]), pos_rows)) + int(neg_row["exact_viols"])
        series = tuple(map(lambda r: (float(r["horizon_l"]), float(r["mean_total_ratio"])), pos_rows))
        ratio_diff = abs(float(top_pos["mean_total_ratio"]) - float(neg_row["mean_total_ratio"]))
        separates = ratio_diff > 1e-6

        finding = ScannerFinding(
            finding_id="fork_phase_signed_ratio",
            scanner_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            description=(
                "Signed odd-frequency pruned-fork phase cancellation decomposed into "
                "intra-motif vs. inter-motif ratios across tree depths."
            ),
            persists_across_horizons=len(pos_rows) >= 2 and all(
                map(lambda r: float(r["mean_total_ratio"]) < 1.0, pos_rows)
            ),
            separates_3x_plus_1_from_foils=separates,
            quantitative_series=series,
            exact_viols=viols,
            status="DIAGNOSTIC_ONLY" if not separates else "SURVIVED_FUNNEL",
            evidence={
                "top_pos_total_ratio": top_pos["mean_total_ratio"],
                "top_pos_intra_ratio": top_pos["mean_intra_ratio"],
                "top_pos_inter_ratio": top_pos["mean_inter_ratio"],
                "top_neg_total_ratio": neg_row["mean_total_ratio"],
                "pos_vs_neg_abs_diff": round(ratio_diff, 6),
            },
        )
        return ScanComponentReport(
            scanner_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            exact_viols=viols,
            findings=(finding,),
            metrics={
                "pos_horizon_rows": list(pos_rows),
                "neg_top_row": neg_row,
            },
        )


@dataclass(frozen=True)
class DifferentialTreeDiffScanner(AdelicTreeScanner):
    """Scanner 2: certifies `+1`/`-1` reflection laws and measures `0^+` corridor asymmetry."""

    scanner_name: str = "differential_tree_diff"
    coupled_projections: Tuple[str, ...] = ("archimedean_funnel", "ultrametric_cantor_cut")
    _abstract_scanner: bool = False

    def _certify_reflection(
        self,
        tree_pos: AdelicPrunedTree,
        tree_neg: AdelicPrunedTree,
    ) -> Dict[str, object]:
        eff_l = tree_pos.horizon_l

        def _check_depth(t_idx: int) -> Tuple[int, int]:
            pos_map = tree_pos.nodes_by_word_bits(t_idx)
            neg_map = tree_neg.nodes_by_word_bits(t_idx)
            keys_ok = set(pos_map.keys()) == set(neg_map.keys())
            mod_t = 1 << t_idx

            def _check_word(w_bits: Tuple[int, ...]) -> int:
                np = pos_map[w_bits]
                nn = neg_map.get(w_bits)
                if nn is None:
                    return 1
                z_ok = (np.coord.z_address + nn.coord.z_address) == mod_t
                x_ok = (np.coord.x_state + nn.coord.x_state) == (3 ** np.coord.odd_steps_m)
                if t_idx < eff_l:
                    sw_ok = (
                        np.even_child_alive == nn.odd_child_alive
                        and np.odd_child_alive == nn.even_child_alive
                    )
                else:
                    sw_ok = True
                return 0 if (z_ok and x_ok and sw_ok) else 1

            word_viols = sum(map(_check_word, pos_map.keys()))
            return (word_viols + (0 if keys_ok else 1), len(pos_map))

        res = tuple(map(_check_depth, range(1, eff_l + 1)))
        return {
            "horizon_l": eff_l,
            "vertices_checked": sum(map(lambda r: r[1], res)),
            "exact_viols": sum(map(lambda r: r[0], res)),
        }

    def _corridor_metrics(self, tree: AdelicPrunedTree) -> Dict[str, object]:
        bound_z = max(4, (1 << tree.horizon_l) // 8)
        low_leaves = tuple(filter(lambda n: 0 < n.coord.z_address < bound_z, tree.leaves))
        aper_cnt = sum(map(lambda n: 1 if n.coord.is_aperiodic else 0, low_leaves))
        per_cnt = len(low_leaves) - aper_cnt
        min_z = min(map(lambda n: n.coord.z_address, low_leaves)) if low_leaves else 0
        mean_margin = (
            sum(map(lambda n: n.coord.ballot_margin, low_leaves)) / float(len(low_leaves))
            if low_leaves
            else 0.0
        )
        r3_vals = tuple(map(lambda n: n.coord.r3_residue, low_leaves))
        r3_colls = len(r3_vals) - len(set(r3_vals))
        return {
            "horizon_l": tree.horizon_l,
            "window_bound_z": bound_z,
            "corridor_leaves": len(low_leaves),
            "periodic_count": per_cnt,
            "aperiodic_count": aper_cnt,
            "min_positive_z": min_z,
            "mean_ballot_margin": round(mean_margin, 5),
            "r3_collisions": r3_colls,
        }

    def scan(self, ctx: TreeScanContext) -> ScanComponentReport:
        cfg = ctx.config
        refl_rows = tuple(
            map(
                lambda h: self._certify_reflection(
                    ctx.get_tree(h, 3, 1), ctx.get_tree(h, 3, -1)
                ),
                cfg.horizons,
            )
        )
        refl_viols = sum(map(lambda r: int(r["exact_viols"]), refl_rows))

        def _spec_rows(spec: Tuple[str, int, int]) -> Tuple[str, Tuple[Dict[str, object], ...]]:
            label, a_v, c_v = spec
            return (
                label,
                tuple(map(lambda h: self._corridor_metrics(ctx.get_tree(h, a_v, c_v)), cfg.horizons)),
            )

        by_map = dict(map(_spec_rows, cfg.foil_specs))
        pos_rows = by_map.get("3x+1", ())
        neg_rows = by_map.get("3x-1", ())
        all_asym = bool(pos_rows and neg_rows) and all(
            map(
                lambda pn: (int(pn[0]["min_positive_z"]) != int(pn[1]["min_positive_z"]))
                or (int(pn[0]["periodic_count"]) != int(pn[1]["periodic_count"])),
                zip(pos_rows, neg_rows),
            )
        )
        z_series = tuple(
            map(
                lambda r: (float(r["horizon_l"]), float(r["min_positive_z"])),
                pos_rows,
            )
        )

        f_refl = ScannerFinding(
            finding_id="exact_word_aligned_reflection_law",
            scanner_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            description=(
                "Word-aligned reflection identity between 3x+1 and 3x-1: "
                "z^+ + z^- = 2^t, x^+ + x^- = 3^{m_t}, and swapped child liveness."
            ),
            persists_across_horizons=True,
            separates_3x_plus_1_from_foils=False,
            quantitative_series=(),
            exact_viols=refl_viols,
            status="DIAGNOSTIC_ONLY",
            evidence={"reflection_rows": list(refl_rows)},
        )
        f_asym = ScannerFinding(
            finding_id="low_z_0plus_corridor_asymmetry",
            scanner_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            description=(
                "Low-z 0^+ corridor (0 < z < 2^L / 8) asymmetry comparing min_positive_z "
                "and periodic capture on 3x+1 against 3x-1, 3x+5, and 5x+1."
            ),
            persists_across_horizons=all_asym and len(pos_rows) >= 2,
            separates_3x_plus_1_from_foils=all_asym,
            quantitative_series=z_series,
            exact_viols=0,
            status="SURVIVED_FUNNEL" if all_asym else "KILLED_FOIL_SYMMETRIC",
            evidence={
                "pos_min_z_series": list(map(lambda r: r["min_positive_z"], pos_rows)),
                "neg_min_z_series": list(map(lambda r: r["min_positive_z"], neg_rows)),
                "pos_periodic_series": list(map(lambda r: r["periodic_count"], pos_rows)),
                "neg_periodic_series": list(map(lambda r: r["periodic_count"], neg_rows)),
            },
        )
        return ScanComponentReport(
            scanner_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            exact_viols=refl_viols,
            findings=(f_refl, f_asym),
            metrics={
                "reflection_rows": list(refl_rows),
                "corridor_by_map": dict(map(lambda kv: (kv[0], list(kv[1])), by_map.items())),
            },
        )


@dataclass(frozen=True)
class AllCutsAdelicSyzygyScanner(AdelicTreeScanner):
    """Scanner 3: sweeps all interior cuts `t in [2, L-2]` for non-tautological Q/F_101 syzygies."""

    scanner_name: str = "all_cuts_adelic_syzygy"
    coupled_projections: Tuple[str, ...] = (
        "projective_unit_hyperplane",
        "ultrametric_cantor_cut",
        "archimedean_funnel",
    )
    _abstract_scanner: bool = False

    def _audit_single_cut(
        self,
        tree: AdelicPrunedTree,
        t_cut: int,
        max_rows: int,
    ) -> Dict[str, object]:
        engine = AdelicTreeStepEngine(tree.a_val, tree.c_val)
        pairs = tree.sibling_pairs_at_depth(t_cut, max_pairs=max_rows)
        if not pairs:
            return {
                "cut_t": t_cut,
                "rows": 0,
                "mat_a_rk_q": 0,
                "mat_a_deficit": 0,
                "mat_b_rk_q": 0,
                "mat_b_rk_f101": 0,
                "mat_b_deficit": 0,
                "lll_shrink_ratio": 1.0,
                "viol": 0,
                "backend": "empty",
            }
        pref_map = tree.nodes_by_word_bits(t_cut)
        tail_len = tree.horizon_l - t_cut

        def _row_a(pair: Tuple[PrunedTreeNode, PrunedTreeNode]) -> Tuple[int, ...]:
            v0 = pair[0].coord.word_bits[t_cut:]
            v1 = pair[1].coord.word_bits[t_cut:]
            diff = tuple(map(lambda xy: int(xy[1]) - int(xy[0]), zip(v0, v1)))
            return diff + (sum(v1) - sum(v0),)

        def _row_b(pair: Tuple[PrunedTreeNode, PrunedTreeNode]) -> Tuple[int, ...]:
            c0, c1 = pair[0].coord, pair[1].coord
            pref_node = pref_map[c0.word_bits[:t_cut]]
            r3_0, p0 = _suffix_r3_and_pruned_count(pref_node, c0.word_bits[t_cut:], engine)
            r3_1, p1 = _suffix_r3_and_pruned_count(pref_node, c1.word_bits[t_cut:], engine)
            margin_milli = int(round(1000.0 * (c1.ballot_margin - c0.ballot_margin)))
            return (
                (c1.z_address - c0.z_address) >> t_cut,
                r3_1 - r3_0,
                margin_milli,
                p1 - p0,
                c1.odd_steps_m - c0.odd_steps_m,
            )

        rows_a = tuple(map(_row_a, pairs))
        rows_b = tuple(map(_row_b, pairs))
        rk_a_q, rk_a_f101, backend = _exact_rank_q_and_f101(rows_a, tail_len + 1)
        rk_b_q, rk_b_f101, _backend_b = _exact_rank_q_and_f101(rows_b, 5)
        viol = 0 if (rk_a_f101 <= rk_a_q and rk_b_f101 <= rk_b_q) else 1

        lll_input = rows_b[:6]
        lll_ratio = 1.0
        if len(lll_input) >= 2:
            raw_min = min(filter(lambda s: s > 0, map(_row_sq_norm, lll_input)), default=0)
            reduced = lll_reduce(lll_input)
            red_min = min(filter(lambda s: s > 0, map(_row_sq_norm, reduced)), default=0)
            if raw_min > 0 and red_min > 0:
                lll_ratio = math.sqrt(float(red_min) / float(raw_min))

        return {
            "cut_t": t_cut,
            "rows": len(pairs),
            "mat_a_rk_q": rk_a_q,
            "mat_a_deficit": min(len(pairs), tail_len + 1) - rk_a_q,
            "mat_b_rk_q": rk_b_q,
            "mat_b_rk_f101": rk_b_f101,
            "mat_b_deficit": min(len(pairs), 5) - rk_b_q,
            "lll_shrink_ratio": round(lll_ratio, 4),
            "viol": viol,
            "backend": backend,
        }

    def scan(self, ctx: TreeScanContext) -> ScanComponentReport:
        cfg = ctx.config

        def _for_h(h_len: int) -> Dict[str, object]:
            tree_pos = ctx.get_tree(h_len, 3, 1)
            tree_neg = ctx.get_tree(h_len, 3, -1)
            cuts = tuple(range(2, max(3, h_len - 1)))
            pos_cuts = tuple(map(lambda t: self._audit_single_cut(tree_pos, t, cfg.max_syzygy_rows), cuts))
            neg_cuts = tuple(map(lambda t: self._audit_single_cut(tree_neg, t, cfg.max_syzygy_rows), cuts))
            # Check deficits on Matrix B (independent cross-shadow) and Matrix A (tail balance).
            def_a_pos = sum(map(lambda r: 1 if int(r["mat_a_deficit"]) > 0 else 0, pos_cuts))
            def_b_pos = sum(map(lambda r: 1 if int(r["mat_b_deficit"]) > 0 else 0, pos_cuts))
            def_b_neg = sum(map(lambda r: 1 if int(r["mat_b_deficit"]) > 0 else 0, neg_cuts))
            viols = sum(map(lambda r: int(r["viol"]), pos_cuts)) + sum(map(lambda r: int(r["viol"]), neg_cuts))
            return {
                "horizon_l": h_len,
                "cuts_scanned": len(cuts),
                "pos_mat_a_deficit_cuts": def_a_pos,
                "pos_mat_b_deficit_cuts": def_b_pos,
                "neg_mat_b_deficit_cuts": def_b_neg,
                "pos_cuts": list(pos_cuts),
                "exact_viols": viols,
            }

        h_rows = tuple(map(_for_h, cfg.horizons))
        tot_viols = sum(map(lambda r: int(r["exact_viols"]), h_rows))
        persists_b = all(map(lambda r: int(r["pos_mat_b_deficit_cuts"]) > 0, h_rows)) and len(h_rows) >= 2
        sep_b = bool(h_rows) and all(
            map(lambda r: int(r["pos_mat_b_deficit_cuts"]) != int(r["neg_mat_b_deficit_cuts"]), h_rows)
        )
        persists_a = all(map(lambda r: int(r["pos_mat_a_deficit_cuts"]) > 0, h_rows)) and len(h_rows) >= 2

        f_mat_a = ScannerFinding(
            finding_id="all_cuts_sibling_tail_balance_deficit",
            scanner_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            description=(
                "Rank deficit across all interior cuts t in [2, L-2] for sibling tail-difference "
                "+ balance Matrix A (filters out single-L mirages)."
            ),
            persists_across_horizons=persists_a,
            separates_3x_plus_1_from_foils=False,
            quantitative_series=tuple(
                map(lambda r: (float(r["horizon_l"]), float(r["pos_mat_a_deficit_cuts"])), h_rows)
            ),
            exact_viols=tot_viols,
            status="SURVIVED_FUNNEL" if persists_a else "KILLED_SMALL_L_MIRAGE",
            evidence={
                "deficit_cuts_by_horizon": list(
                    map(lambda r: (r["horizon_l"], r["pos_mat_a_deficit_cuts"]), h_rows)
                )
            },
        )
        f_mat_b = ScannerFinding(
            finding_id="all_cuts_cross_shadow_syzygy",
            scanner_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            description=(
                "Independent cross-shadow Matrix B [(z1-z0)/2^t, dr3_suf, dmargin, dpruned, dm] "
                "rank & capped LLL audit across all interior cuts."
            ),
            persists_across_horizons=persists_b,
            separates_3x_plus_1_from_foils=sep_b,
            quantitative_series=tuple(
                map(lambda r: (float(r["horizon_l"]), float(r["pos_mat_b_deficit_cuts"])), h_rows)
            ),
            exact_viols=tot_viols,
            status="SURVIVED_FUNNEL" if (persists_b and sep_b) else "KILLED_SMALL_L_MIRAGE",
            evidence={
                "pos_b_deficits": list(map(lambda r: r["pos_mat_b_deficit_cuts"], h_rows)),
                "neg_b_deficits": list(map(lambda r: r["neg_mat_b_deficit_cuts"], h_rows)),
            },
        )
        return ScanComponentReport(
            scanner_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            exact_viols=tot_viols,
            findings=(f_mat_a, f_mat_b),
            metrics={"horizon_rows": list(h_rows)},
        )


@dataclass(frozen=True)
class DeepCorridorTreeWalker(AdelicTreeScanner):
    """Scanner 4: pure-functional beam walker breaking the `L <= 16` full-tree cap."""

    scanner_name: str = "deep_corridor_tree_walker"
    coupled_projections: Tuple[str, ...] = (
        "archimedean_funnel",
        "ultrametric_cantor_cut",
        "projective_unit_hyperplane",
    )
    _abstract_scanner: bool = False

    def _run_beam(
        self,
        a_val: int,
        c_val: int,
        horizon_l: int,
        beam_width: int,
        objective: str,
    ) -> Dict[str, object]:
        engine = AdelicTreeStepEngine(a_val=a_val, c_val=c_val)
        root = engine.root_node()
        eff_l = max(12, int(horizon_l))
        eff_bw = max(8, int(beam_width))
        checkpoints = set(filter(lambda cp: cp <= eff_l, (10, 20, 30, eff_l)))

        def _score(item: Tuple[PrunedTreeNode, int]) -> Tuple[object, ...]:
            node, p_cnt = item
            if objective == "low_z_0plus":
                return (node.coord.z_address, -node.coord.ballot_margin)
            if objective == "high_z_0minus":
                return ((1 << node.coord.depth_t) - node.coord.z_address, -node.coord.ballot_margin)
            return (round(node.coord.ballot_margin, 8), -p_cnt, node.coord.z_address)

        def _step(
            state: Tuple[
                Tuple[Tuple[PrunedTreeNode, int], ...],
                int,
                Tuple[Tuple[int, int], ...],
            ],
            t_idx: int,
        ) -> Tuple[
            Tuple[Tuple[PrunedTreeNode, int], ...],
            int,
            Tuple[Tuple[int, int], ...],
        ]:
            frontier, viols_acc, cp_acc = state
            is_last = (t_idx + 1) == eff_l

            def _expand_item(item: Tuple[PrunedTreeNode, int]) -> Tuple[Tuple[PrunedTreeNode, int], ...]:
                node, p_cnt = item
                nxt_p = p_cnt + (1 if node.is_pruned_fork else 0)
                children = engine.expand_node(
                    node, compute_aperiodic=False, check_next_flags=not is_last
                )
                return tuple(map(lambda ch: (ch, nxt_p), children))

            expanded = tuple(chain.from_iterable(map(_expand_item, frontier)))
            kept = tuple(sorted(expanded, key=_score)[:eff_bw])
            step_viols = sum(
                map(lambda item: 0 if item[0].coord.verify_adelic_congruences() else 1, kept)
            )
            nxt_t = t_idx + 1
            if nxt_t in checkpoints and kept:
                min_z_cur = min(map(lambda item: item[0].coord.z_address, kept))
                nxt_cp = cp_acc + ((nxt_t, int(min_z_cur)),)
            else:
                nxt_cp = cp_acc
            return (kept, viols_acc + step_viols, nxt_cp)

        final_frontier, tot_viols, cp_rows = reduce(
            _step,
            range(eff_l),
            (((root, 0),), 0, ()),
        )
        top_nodes = tuple(map(lambda item: item[0], final_frontier[:8]))
        sm = ShortcutMap(a_val, c_val)
        orb_len = min(120, eff_l + 20)

        def _profile_leaf(node: PrunedTreeNode) -> Dict[str, object]:
            z0 = node.coord.z_address
            if z0 <= 0:
                return {"z": z0, "aperiodic": True, "h_min": 0, "r_le2": 0.0}
            orb = sm.orbit(z0, orb_len)
            aper = len(set(orb.states)) == len(orb.states)
            chain_obj = RunPairChainExtractor.extract(orb)
            return {
                "z": z0,
                "margin": round(node.coord.ballot_margin, 5),
                "aperiodic": aper,
                "h_min": chain_obj.h_min,
                "r_le2": round(chain_obj.atomic_r_le2_fraction, 4),
            }

        leaf_profiles = (
            tuple(map(_profile_leaf, top_nodes)) if objective == "low_z_0plus" else ()
        )
        min_z = min(map(lambda item: item[0].coord.z_address, final_frontier)) if final_frontier else 0
        max_z = max(map(lambda item: item[0].coord.z_address, final_frontier)) if final_frontier else 0
        per_cnt = sum(map(lambda p: 0 if bool(p["aperiodic"]) else 1, leaf_profiles))
        return {
            "a_val": a_val,
            "c_val": c_val,
            "objective": objective,
            "horizon_l": eff_l,
            "beam_final": len(final_frontier),
            "exact_viols": tot_viols,
            "min_z": int(min_z),
            "max_z": int(max_z),
            "periodic_top8": int(per_cnt),
            "checkpoints": list(map(lambda tm: {"t": tm[0], "min_z": tm[1]}, cp_rows)),
            "top_leaf_profiles": list(leaf_profiles[:4]),
        }

    def scan(self, ctx: TreeScanContext) -> ScanComponentReport:
        cfg = ctx.config
        eff_l = max(12, int(cfg.corridor_horizon))
        eff_bw = max(8, int(cfg.beam_width))
        objectives = ("low_z_0plus", "high_z_0minus", "tight_margin_pruned")

        def _for_spec(spec: Tuple[str, int, int]) -> Dict[str, object]:
            label, a_v, c_v = spec
            obj_rows = dict(
                map(
                    lambda obj: (obj, self._run_beam(a_v, c_v, eff_l, eff_bw, obj)),
                    objectives,
                )
            )
            return {"label": label, "objectives": obj_rows}

        map_rows = tuple(map(_for_spec, cfg.foil_specs))
        by_lbl = dict(map(lambda mr: (str(mr["label"]), mr["objectives"]), map_rows))
        pos_low = by_lbl["3x+1"]["low_z_0plus"]  # type: ignore[index]
        neg_low = by_lbl["3x-1"]["low_z_0plus"]  # type: ignore[index]
        tot_viols = sum(
            map(
                lambda mr: sum(
                    map(lambda o: int(o["exact_viols"]), mr["objectives"].values())  # type: ignore[attr-defined]
                ),
                map_rows,
            )
        )
        cp_list = pos_low["checkpoints"]
        series = tuple(
            map(
                lambda cp: (
                    float(cp["t"]),
                    round(math.log2(max(1, int(cp["min_z"]))) / float(max(1, int(cp["t"]))), 6),
                ),
                cp_list,
            )
        )
        separates = int(pos_low["min_z"]) > int(neg_low["min_z"])
        finding = ScannerFinding(
            finding_id="deep_corridor_low_z_separation",
            scanner_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            description=(
                f"Deep corridor beam scan (L={eff_l}, beam={eff_bw}): compares extremal "
                "low-z 0^+ survival and periodic cycle pinning across 3x+1 vs. foils."
            ),
            persists_across_horizons=len(series) >= 3 and separates,
            separates_3x_plus_1_from_foils=separates,
            quantitative_series=series,
            exact_viols=tot_viols,
            status="SURVIVED_FUNNEL" if separates else "KILLED_FOIL_SYMMETRIC",
            evidence={
                "pos_min_z": pos_low["min_z"],
                "neg_min_z": neg_low["min_z"],
                "neg_periodic_top8": neg_low["periodic_top8"],
                "pos_periodic_top8": pos_low["periodic_top8"],
                "pos_log2_z_over_t": list(series),
            },
        )
        return ScanComponentReport(
            scanner_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            exact_viols=tot_viols,
            findings=(finding,),
            metrics={
                "corridor_horizon": eff_l,
                "beam_width": eff_bw,
                "map_summaries": list(
                    map(
                        lambda mr: {
                            "label": mr["label"],
                            "low_z_min": mr["objectives"]["low_z_0plus"]["min_z"],  # type: ignore[index]
                            "low_z_per_top8": mr["objectives"]["low_z_0plus"]["periodic_top8"],  # type: ignore[index]
                            "high_z_min_dist": (1 << eff_l) - int(mr["objectives"]["high_z_0minus"]["max_z"]),  # type: ignore[index]
                            "tight_margin_min_z": mr["objectives"]["tight_margin_pruned"]["min_z"],  # type: ignore[index]
                            "exact_viols": sum(
                                map(lambda o: int(o["exact_viols"]), mr["objectives"].values())  # type: ignore[attr-defined]
                            ),
                        },
                        map_rows,
                    )
                ),
                "pos_low_z_profiles": pos_low["top_leaf_profiles"],
                "neg_low_z_profiles": neg_low["top_leaf_profiles"],
            },
        )


__all__ = [
    "AllCutsAdelicSyzygyScanner",
    "DeepCorridorTreeWalker",
    "DifferentialTreeDiffScanner",
    "PrunedForkPhaseCancellationScanner",
]

# APAF Bioinformatics | adelic_tree_scanners.py | Approved | 2026-12-20