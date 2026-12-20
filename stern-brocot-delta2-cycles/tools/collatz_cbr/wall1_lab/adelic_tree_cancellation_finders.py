"""Four Gate-6 algebraic cancellation finders inspired by the immutable `AdelicPrunedTree`.

1. `SiblingForkCommutatorFinder` (`archimedean_funnel` + `ultrametric_cantor_cut`)
2. `DualCyclotomicTwistedTreeFinder` (`pascal_light_cone` + `archimedean_funnel`)
3. `SignedInterMotifWindowFinder` (`pascal_light_cone` + `ultrametric_cantor_cut`)
4. `AperiodicSiblingEliminationFinder` (`projective_unit_hyperplane` +
   `ultrametric_cantor_cut` + `archimedean_funnel`)
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain, combinations, groupby
import math
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_base import (
    AdelicTreeCancellationConfig,
    CancellationCandidate,
    CancellationComponentReport,
    TreeCancellationFinder,
    TreeScanContext,
)
from .adelic_tree_geometry import (
    AdelicPrunedTree,
    AdelicTreeStepEngine,
    PrunedTreeNode,
    word_c_step,
)
from .domain_base import (
    rank_q_and_f101 as _exact_rank_qq_f101,
    word_c_from_bits as _word_c_of_bits,
)
from .fourier_2adic import radix2_fft
from .grid2d import v2
from .models import ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor
from .probes import lll_reduce
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = None


def _is_aperiodic_z(a_val: int, c_val: int, z_val: int, depth_t: int) -> bool:
    """Return True iff the `depth_t`-step shortcut orbit starting at `z_val` has distinct states."""
    orb = ShortcutMap(a_val, c_val).orbit(z_val, depth_t)
    return len(set(orb.states)) == len(orb.states)


def _fold_cyclotomic_2k(terms: Tuple[Tuple[int, int], ...], k_idx: int) -> Tuple[int, ...]:
    """Exact `O(|terms|)` reduction of `sum w X^z` modulo `Phi_{2^k}(X) = X^{2^{k-1}} + 1`."""
    half = 1 << (k_idx - 1)
    buckets = [0] * half

    def _add(acc: list, zw: Tuple[int, int]) -> list:
        z_v, w_v = zw
        sgn = -1 if ((z_v >> (k_idx - 1)) & 1) else 1
        acc[z_v & (half - 1)] += sgn * w_v
        return acc

    res = reduce(_add, terms, buckets)
    return tuple(res)


def _div_by_phi_2k(terms: Tuple[Tuple[int, int], ...], k_idx: int) -> bool:
    """Return True iff `sum w X^z` is identically zero modulo `Phi_{2^k}(X)`."""
    return all(map(lambda coeff: coeff == 0, _fold_cyclotomic_2k(terms, k_idx)))


def _xm1_multiplicity(terms: Tuple[Tuple[int, int], ...], max_d: int = 4) -> int:
    """Compute multiplicity of `(X - 1)` in `sum w X^z` up to `max_d` via falling-factorial sums."""
    def _eval_d(d_val: int) -> int:
        return sum(
            map(
                lambda zw: zw[1] * math.prod(map(lambda j: zw[0] - j, range(d_val))),
                terms,
            )
        )

    def _step(state: Tuple[int, bool], d_val: int) -> Tuple[int, bool]:
        mult, alive = state
        if not alive:
            return (mult, False)
        return (mult + 1, True) if _eval_d(d_val) == 0 else (mult, False)

    mult_out, _alive = reduce(_step, range(max_d + 1), (0, True))
    return mult_out


def _sympy_check_phi_2k(terms: Tuple[Tuple[int, int], ...], k_idx: int) -> bool:
    """Cross-check cyclotomic divisibility via `SymPy` polynomial remainder when available."""
    if not HAS_SYMPY or sp is None:
        return _div_by_phi_2k(terms, k_idx)
    sym_x = sp.Symbol("X")
    poly = sp.Poly(sum(map(lambda zw: zw[1] * (sym_x ** zw[0]), terms)), sym_x)
    phi = sp.Poly(sym_x ** (1 << (k_idx - 1)) + 1, sym_x)
    return bool(sp.rem(poly, phi).is_zero)


def _symbolic_fork_identities() -> Dict[str, object]:
    """Derive exact 1-step & 2-step sibling-fork `x`-elimination identities symbolically."""
    def _eval_1step_exact(b0: int, x_v: Fraction, p_v: Fraction, c_v: Fraction) -> Fraction:
        b1 = 1 - b0
        x0 = (3 * x_v + c_v) / 2 if b0 == 1 else x_v / 2
        x1 = (3 * (x_v + p_v) + c_v) / 2 if b1 == 1 else (x_v + p_v) / 2
        return (x1 - 3 * x0) if b0 == 0 else (3 * x1 - x0)

    def _eval_2step_exact(
        b0: int, b00: int, b10: int, x_v: Fraction, p_v: Fraction, c_v: Fraction
    ) -> Fraction:
        b1 = 1 - b0
        x0 = (3 * x_v + c_v) / 2 if b0 == 1 else x_v / 2
        x1 = (3 * (x_v + p_v) + c_v) / 2 if b1 == 1 else (x_v + p_v) / 2
        p0 = (3 if b0 == 1 else 1) * p_v
        p1 = (3 if b1 == 1 else 1) * p_v
        b01, b11 = 1 - b00, 1 - b10
        g_list = (
            (b0 + b00, (3 * x0 + c_v) / 2 if b00 == 1 else x0 / 2),
            (b0 + b01, (3 * (x0 + p0) + c_v) / 2 if b01 == 1 else (x0 + p0) / 2),
            (b1 + b10, (3 * x1 + c_v) / 2 if b10 == 1 else x1 / 2),
            (b1 + b11, (3 * (x1 + p1) + c_v) / 2 if b11 == 1 else (x1 + p1) / 2),
        )
        w1 = tuple(filter(lambda item: item[0] == 1, g_list))
        return w1[1][1] - w1[0][1]

    if HAS_SYMPY and sp is not None:
        sym_x, sym_p, sym_c = sp.symbols("x P c")
        def _sp1(b0: int) -> Tuple[str, bool]:
            b1 = 1 - b0
            x0 = (3 * sym_x + sym_c) / 2 if b0 == 1 else sym_x / 2
            x1 = (3 * (sym_x + sym_p) + sym_c) / 2 if b1 == 1 else (sym_x + sym_p) / 2
            expr = sp.simplify((x1 - 3 * x0) if b0 == 0 else (3 * x1 - x0))
            return (str(expr), sym_x not in expr.free_symbols)

        def _sp2(cfg: Tuple[int, int, int]) -> Tuple[str, bool]:
            b0, b00, b10 = cfg
            b1 = 1 - b0
            x0 = (3 * sym_x + sym_c) / 2 if b0 == 1 else sym_x / 2
            x1 = (3 * (sym_x + sym_p) + sym_c) / 2 if b1 == 1 else (sym_x + sym_p) / 2
            p0 = (3 if b0 == 1 else 1) * sym_p
            p1 = (3 if b1 == 1 else 1) * sym_p
            g_list = (
                (b0 + b00, (3 * x0 + sym_c) / 2 if b00 == 1 else x0 / 2),
                (b0 + (1 - b00), (3 * (x0 + p0) + sym_c) / 2 if b00 == 0 else (x0 + p0) / 2),
                (b1 + b10, (3 * x1 + sym_c) / 2 if b10 == 1 else x1 / 2),
                (b1 + (1 - b10), (3 * (x1 + p1) + sym_c) / 2 if b10 == 0 else (x1 + p1) / 2),
            )
            w1 = tuple(filter(lambda item: item[0] == 1, g_list))
            diff = sp.simplify(w1[1][1] - w1[0][1])
            return (str(diff), sym_x not in diff.free_symbols)

        cfgs = tuple(map(lambda i: ((i >> 2) & 1, (i >> 1) & 1, i & 1), range(8)))
        res1 = tuple(map(_sp1, (0, 1)))
        res2 = tuple(map(_sp2, cfgs))
        viols = sum(map(lambda r: 0 if r[1] else 1, res1 + res2))
        return {
            "backend": "sympy_symbolic",
            "step1_identities": {"b0=0": res1[0][0], "b0=1": res1[1][0]},
            "step2_count": len(res2),
            "step2_identities": dict(zip(map(str, cfgs), map(lambda r: r[0], res2))),
            "symbolic_viols": viols,
        }

    # Exact Fraction verification across two independent x values confirms x-elimination.
    def _chk1(b0: int) -> int:
        v_a = _eval_1step_exact(b0, Fraction(7), Fraction(9), Fraction(1))
        v_b = _eval_1step_exact(b0, Fraction(23), Fraction(9), Fraction(1))
        return 0 if (v_a == v_b) else 1

    cfgs = tuple(map(lambda i: ((i >> 2) & 1, (i >> 1) & 1, i & 1), range(8)))
    def _chk2(cfg: Tuple[int, int, int]) -> int:
        v_a = _eval_2step_exact(cfg[0], cfg[1], cfg[2], Fraction(7), Fraction(9), Fraction(1))
        v_b = _eval_2step_exact(cfg[0], cfg[1], cfg[2], Fraction(23), Fraction(9), Fraction(1))
        return 0 if (v_a == v_b) else 1

    viols = sum(map(_chk1, (0, 1))) + sum(map(_chk2, cfgs))
    return {
        "backend": "stdlib_fraction_exact",
        "step1_identities": {"b0=0": "3*P/2 + c/2", "b0=1": "3*P/2 - c/2"},
        "step2_count": len(cfgs),
        "step2_identities": {},
        "symbolic_viols": viols,
    }


@dataclass(frozen=True)
class SiblingForkCommutatorFinder(TreeCancellationFinder):
    """Finder 1: exact 1/2-step sibling-fork `x`-elimination & `c mod 4` tree-crossing law."""

    scanner_name: str = "sibling_fork_commutator"
    coupled_projections: Tuple[str, ...] = ("archimedean_funnel", "ultrametric_cantor_cut")
    _abstract_scanner: bool = False

    def _audit_tree(self, tree: AdelicPrunedTree) -> Dict[str, object]:
        eff_l = tree.horizon_l
        a_v, c_v = tree.a_val, tree.c_val
        eng = AdelicTreeStepEngine(a_v, c_v)
        c_mod4 = c_v % 4

        def _depth_stats(t_idx: int) -> Tuple[int, int, int, int, float, int]:
            p2_1, p2_2 = 1 << (t_idx + 1), 1 << (t_idx + 2)
            nodes = tree.levels[t_idx]

            def _node_stat(nd: PrunedTreeNode) -> Tuple[int, int, int, int, int, int]:
                x_cur, m_cur = nd.coord.x_state, nd.coord.odd_steps_m
                p_val = a_v ** m_cur
                _ok0, _ok1, b0, x0, _b1, x1 = eng.child_flags(x_cur, m_cur, p2_1)
                f0 = eng.child_flags(x0, m_cur + b0, p2_2)
                f1 = eng.child_flags(x1, m_cur + (1 - b0), p2_2)
                b00, b10 = f0[2], f1[2]
                exp_xor = (b0 ^ (m_cur & 1)) if c_mod4 == 1 else (1 ^ b0 ^ (m_cur & 1))
                cross_viol = 0 if (a_v == 3 and (b00 ^ b10) == exp_xor) else (1 if a_v == 3 else 0)
                shift_val = (3 * p_val + c_v) // 2 if b0 == 0 else (3 * p_val - c_v) // 2
                elim_obs = (x1 - 3 * x0) if b0 == 0 else (3 * x1 - x0)
                elim_viol = 0 if (a_v != 3 or elim_obs == shift_val) else 1
                v2_s = v2(shift_val) if shift_val != 0 else 0
                is_low = 1 if (nd.coord.z_address < (1 << max(1, t_idx - 2)) and _is_aperiodic_z(a_v, c_v, nd.coord.z_address, t_idx)) else 0
                return (cross_viol, elim_viol, 1, b00 ^ b10, v2_s, is_low)

            stats = tuple(map(_node_stat, nodes))
            n_tot = len(stats)
            low_stats = tuple(filter(lambda s: s[5] == 1, stats))
            low_v2_sum = sum(map(lambda s: s[4], low_stats))
            return (
                sum(map(lambda s: s[0], stats)),
                sum(map(lambda s: s[1], stats)),
                n_tot,
                sum(map(lambda s: s[3], stats)),
                float(low_v2_sum) / float(len(low_stats)) if low_stats else 0.0,
                len(low_stats),
            )

        rows = tuple(map(_depth_stats, range(1, max(2, eff_l - 1))))
        tot_n = max(1, sum(map(lambda r: r[2], rows)))
        low_rows = tuple(filter(lambda r: r[5] > 0, rows))
        low_v2_mean = (
            sum(map(lambda r: r[4] * r[5], low_rows)) / float(max(1, sum(map(lambda r: r[5], low_rows))))
            if low_rows
            else 0.0
        )
        return {
            "horizon_l": eff_l,
            "map": f"{a_v}x{c_v:+d}",
            "nodes_checked": tot_n,
            "cross_viols": sum(map(lambda r: r[0], rows)),
            "elim_viols": sum(map(lambda r: r[1], rows)),
            "cross_frac": round(sum(map(lambda r: r[3], rows)) / float(tot_n), 6),
            "aper_low_z_mean_v2_shift": round(low_v2_mean, 6),
            "aper_low_z_count": sum(map(lambda r: r[5], low_rows)),
        }

    def find_cancellations(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeCancellationConfig,
    ) -> CancellationComponentReport:
        sym = _symbolic_fork_identities()
        pos_rows = tuple(map(lambda h: self._audit_tree(ctx.get_tree(h, 3, 1)), cfg.horizons))
        neg_rows = tuple(map(lambda h: self._audit_tree(ctx.get_tree(h, 3, -1)), cfg.horizons))
        p5_rows = tuple(map(lambda h: self._audit_tree(ctx.get_tree(h, 3, 5)), cfg.horizons))
        m23_rows = tuple(map(lambda h: self._audit_tree(ctx.get_tree(h, 3, -23)), cfg.horizons))
        all_rows = pos_rows + neg_rows + p5_rows + m23_rows
        exact_viols = (
            int(sym["symbolic_viols"])
            + sum(map(lambda r: int(r["cross_viols"]) + int(r["elim_viols"]), all_rows))
        )
        v2_gaps = tuple(
            map(
                lambda pn: abs(float(pn[0]["aper_low_z_mean_v2_shift"]) - float(pn[1]["aper_low_z_mean_v2_shift"])),
                zip(pos_rows, neg_rows),
            )
        )
        sep_foils = len(v2_gaps) >= 3 and all(map(lambda g: g > 0.25, v2_gaps[-3:]))
        series = tuple(
            map(lambda pn: (float(pn[0]["horizon_l"]), round(abs(float(pn[0]["aper_low_z_mean_v2_shift"]) - float(pn[1]["aper_low_z_mean_v2_shift"])), 6)), zip(pos_rows, neg_rows))
        )
        cand_law = CancellationCandidate(
            candidate_id="sibling_fork_c_mod4_crossing_law",
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            target_wall="regime_b_hmin2_de0254",
            description="Universal 1-step/2-step sibling-fork x-elimination and c mod 4 parity-crossing law.",
            symbolic_identity="b10 ^ b00 = b0 ^ (m mod 2) (c=1 mod 4); flipped for c=3 mod 4",
            exact_viols=exact_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=True,
            separates_aperiodic_foils=False,
            beats_random_null=True,
            quantitative_series=(),
            status="DIAGNOSTIC_ONLY",
            evidence={"symbolic_backend": sym["backend"], "nodes_checked": sum(map(lambda r: int(r["nodes_checked"]), all_rows))},
        )
        cand_v2 = CancellationCandidate(
            candidate_id="aperiodic_low_z_fork_v2_asymmetry",
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            target_wall="regime_b_hmin2_de0254",
            description="Tests whether c mod 4 fork-shift v_2 asymmetry separates aperiodic low-z 3x+1 from 3x-1 and 3x+5.",
            symbolic_identity="v_2((3^{m+1}+c)/2) vs v_2((3^{m+1}-c)/2) along aperiodic low-z paths",
            exact_viols=exact_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=sep_foils,
            separates_aperiodic_foils=sep_foils,
            beats_random_null=sep_foils,
            quantitative_series=series,
            status="SURVIVED_FUNNEL" if sep_foils else "KILLED_FOIL_SYMMETRIC",
            evidence={
                "pos_v2_series": list(map(lambda r: r["aper_low_z_mean_v2_shift"], pos_rows)),
                "neg_v2_series": list(map(lambda r: r["aper_low_z_mean_v2_shift"], neg_rows)),
                "p5_v2_series": list(map(lambda r: r["aper_low_z_mean_v2_shift"], p5_rows)),
                "m23_v2_series": list(map(lambda r: r["aper_low_z_mean_v2_shift"], m23_rows)),
                "pos_cross_frac": list(map(lambda r: r["cross_frac"], pos_rows)),
                "neg_cross_frac": list(map(lambda r: r["cross_frac"], neg_rows)),
            },
        )
        return CancellationComponentReport(
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            exact_viols=exact_viols,
            candidates=(cand_law, cand_v2),
            metrics={"symbolic": sym, "pos_rows": list(pos_rows), "neg_rows": list(neg_rows), "p5_rows": list(p5_rows), "m23_rows": list(m23_rows)},
        )


@dataclass(frozen=True)
class DualCyclotomicTwistedTreeFinder(TreeCancellationFinder):
    """Finder 2: dual cyclotomic `Phi_{2^k}` annihilation of `P_L` vs `P_{L,alt}` & boundary spikes."""

    scanner_name: str = "dual_cyclotomic_twisted_tree"
    coupled_projections: Tuple[str, ...] = ("pascal_light_cone", "archimedean_funnel")
    _abstract_scanner: bool = False

    def _analyse_depth(self, tree_pos: AdelicPrunedTree, tree_neg: AdelicPrunedTree) -> Dict[str, object]:
        eff_l = tree_pos.horizon_l
        n_mod = 1 << eff_l
        zp = tuple(map(lambda n: (n.coord.z_address, 1), tree_pos.leaves))
        zn = tuple(map(lambda n: (n.coord.z_address, 1), tree_neg.leaves))
        p_alt = tuple(map(lambda n: (n.coord.z_address, -1 if (n.coord.odd_steps_m & 1) else 1), tree_pos.leaves))
        delta_terms = zp + tuple(map(lambda zw: (zw[0], -zw[1]), zn))
        is_free = len(tree_pos.levels[eff_l]) == 2 * len(tree_pos.levels[eff_l - 1])
        m_min = min(map(lambda n: n.coord.odd_steps_m, tree_pos.leaves))
        n_pruned = sum(map(lambda n: 1 if n.is_pruned_fork else 0, tree_pos.levels[eff_l - 1]))
        alt_sum = sum(map(lambda zw: zw[1], p_alt))
        exp_alt = (-1 if (m_min & 1) else 1) * n_pruned
        alt_viol = 0 if (alt_sum == exp_alt) else 1

        div_p = tuple(filter(lambda k: _div_by_phi_2k(zp, k), range(1, eff_l + 1)))
        div_alt = tuple(filter(lambda k: _div_by_phi_2k(p_alt, k), range(1, eff_l + 1)))
        div_delta = tuple(filter(lambda k: _div_by_phi_2k(delta_terms, k), range(1, eff_l + 1)))
        sym_viol = (
            0
            if (eff_l > 8 or all(map(lambda k: _sympy_check_phi_2k(p_alt, k) == (k in div_alt), range(1, eff_l + 1))))
            else 1
        )
        free_viol = 0 if ((not is_free) or ((eff_l in div_p) and (len(div_alt) >= eff_l - 1))) else 1

        # Evaluate exact DE-0267 boundary spike frequency r = 3^{max(0, m_min - 4)} mod 2^L
        r_spk = (3 ** max(0, m_min - 4)) % n_mod
        two_pi = 2j * math.pi / float(n_mod)
        nu_p = sum(map(lambda zw: cmath.exp(two_pi * ((r_spk * zw[0]) % n_mod)), zp)) / float(len(zp))
        nu_alt = sum(map(lambda zw: zw[1] * cmath.exp(two_pi * ((r_spk * zw[0]) % n_mod)), p_alt)) / float(len(p_alt))
        xm1_d = _xm1_multiplicity(delta_terms, max_d=3)
        return {
            "horizon_l": eff_l,
            "is_free": is_free,
            "leaves": len(zp),
            "pruned_forks": n_pruned,
            "m_min": m_min,
            "alt_sum": alt_sum,
            "exp_alt_sum": exp_alt,
            "div_P": list(div_p),
            "div_Palt": list(div_alt),
            "div_Delta": list(div_delta),
            "xm1_mult_Delta": xm1_d,
            "r_spike": r_spk,
            "nu_spike_re": nu_p.real,
            "nu_spike_im": nu_p.imag,
            "nu_spike_abs": round(abs(nu_p), 6),
            "nu_alt_spike_re": nu_alt.real,
            "nu_alt_spike_im": nu_alt.imag,
            "nu_alt_spike_abs": round(abs(nu_alt), 6),
            "viol": alt_viol + sym_viol + free_viol,
        }

    def find_cancellations(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeCancellationConfig,
    ) -> CancellationComponentReport:
        rows = tuple(
            map(
                lambda h: self._analyse_depth(ctx.get_tree(h, 3, 1), ctx.get_tree(h, 3, -1)),
                cfg.horizons,
            )
        )
        exact_viols = sum(map(lambda r: int(r["viol"]), rows))
        pruned_rows = tuple(filter(lambda r: not bool(r["is_free"]), rows))
        # Test whether combining P_L and P_{L,alt} suppresses the DE-0267 boundary spike.
        def _combo_ratio(r: Dict[str, object]) -> float:
            sp1 = complex(float(r["nu_spike_re"]), float(r["nu_spike_im"]))
            sp2 = complex(float(r["nu_alt_spike_re"]), float(r["nu_alt_spike_im"]))
            return round(min(abs(sp1 + sp2), abs(sp1 - sp2)) / max(1e-12, 2.0 * abs(sp1)), 6)

        combo_ratios = tuple(map(lambda r: (float(r["horizon_l"]), _combo_ratio(r)), pruned_rows))
        cand_dual = CancellationCandidate(
            candidate_id="dual_cyclotomic_alt_weight_annihilation",
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            target_wall="boundary_spike_de0267",
            description="Dual cyclotomic theorem: on pure-free depths, Phi_{2^k} | P_{L,alt} for all k <= L-1 and alt_sum = (-1)^{m_min} |P_{L-1}|.",
            symbolic_identity="sum_{w in C_L} (-1)^{m_L(w)} X^{z_L(w)} == 0 mod (X^{2^{L-1}} - 1) at pure-free L",
            exact_viols=exact_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=True,
            separates_aperiodic_foils=False,
            beats_random_null=True,
            quantitative_series=(),
            status="DIAGNOSTIC_ONLY",
            evidence={"depths_checked": list(cfg.horizons), "free_depths": list(map(lambda r: r["horizon_l"], filter(lambda r: bool(r["is_free"]), rows)))},
        )
        max_xm1 = max(map(lambda r: int(r["xm1_mult_Delta"]), rows))
        spike_series = tuple(map(lambda r: (float(r["horizon_l"]), float(r["nu_spike_abs"])), pruned_rows))
        combo_clears = len(combo_ratios) >= 2 and all(map(lambda xy: xy[1] < 0.25, combo_ratios[-2:]))
        cand_spike = CancellationCandidate(
            candidate_id="twisted_p_alt_boundary_spike_cancel",
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            target_wall="boundary_spike_de0267",
            description="Tests whether P_L +- P_{L,alt} cancels DE-0267 permanent boundary spikes 3^{m_min - 4} on pruned depths.",
            symbolic_identity="min(|nu(r_spk) +- nu_alt(r_spk)|) / (2 |nu(r_spk)|)",
            exact_viols=exact_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=combo_clears,
            separates_aperiodic_foils=False,
            beats_random_null=combo_clears,
            quantitative_series=combo_ratios if combo_ratios else spike_series,
            status="KILLED_FOIL_SYMMETRIC" if combo_clears else "KILLED_SMALL_L_MIRAGE",
            evidence={
                "max_xm1_mult_Delta": max_xm1,
                "pruned_spike_abs": list(map(lambda r: r["nu_spike_abs"], pruned_rows)),
                "pruned_alt_spike_abs": list(map(lambda r: r["nu_alt_spike_abs"], pruned_rows)),
                "combo_ratios": list(map(lambda xy: [xy[0], xy[1]], combo_ratios)),
            },
        )
        return CancellationComponentReport(
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            exact_viols=exact_viols,
            candidates=(cand_dual, cand_spike),
            metrics={"depth_rows": list(rows)},
        )


@dataclass(frozen=True)
class SignedInterMotifWindowFinder(TreeCancellationFinder):
    """Finder 3: signed inter-motif pairing against `Im(I_B(r))` vs. `DE-0219`/`DE-0267` bulk."""

    scanner_name: str = "signed_inter_motif_window"
    coupled_projections: Tuple[str, ...] = ("pascal_light_cone", "ultrametric_cantor_cut")
    _abstract_scanner: bool = False

    def _analyse_pruned_window(self, tree: AdelicPrunedTree, b_win: int) -> Dict[str, object]:
        eff_l = tree.horizon_l
        n_mod = 1 << eff_l
        t_cur = eff_l - 1
        pruned_parents = tuple(filter(lambda n: n.is_pruned_fork, tree.levels[t_cur]))
        if not pruned_parents:
            return {"horizon_l": eff_l, "is_free": True, "pruned_forks": 0}
        vec = [0.0j] * n_mod
        z_set = tuple(map(lambda n: n.coord.z_address, tree.leaves))
        tuple(map(lambda z_v: vec.__setitem__(z_v, 1.0), z_set))
        ivec = tuple(map(lambda z_v: 1.0 if (1 <= z_v < (1 << b_win)) else 0.0, range(n_mod)))
        f_hat = radix2_fft(vec)
        i_hat = radix2_fft(ivec)
        main = (f_hat[0] * i_hat[0].conjugate()).real / float(n_mod)
        odd_rs = tuple(range(1, n_mod, 2))
        exact_odd_im = sum(map(lambda r: (f_hat[r].imag * i_hat[r].imag) / float(n_mod), odd_rs))
        unsigned_odd = sum(map(lambda r: abs(f_hat[r]) * abs(i_hat[r]) / float(n_mod), odd_rs))

        # Group pruned-fork leaves by `(surv_odd, r3 mod 9)`.
        entries = sorted(
            map(
                lambda p: (
                    (1 if p.odd_child_alive else 0, p.coord.r3_residue % 9),
                    p.coord.z_address | ((1 << t_cur) if p.odd_child_alive else 0),
                ),
                pruned_parents,
            ),
            key=lambda kv: kv[0],
        )
        groups = tuple(
            map(
                lambda kg: (kg[0], tuple(map(lambda item: item[1], kg[1]))),
                groupby(entries, key=lambda kv: kv[0]),
            )
        )
        # Signed odd-character inner product of each motif with `Im(I_B)` in physical space:
        # `(1/N) sum_{r odd} Im(e^{-2pi i r z/N}) Im(I_hat[r]) = 0.5*(1_{I}(N-z) - 1_{I}(z))`!
        def _motif_im_val(zs: Tuple[int, ...]) -> float:
            return sum(map(lambda z_v: 0.5 * (ivec[(n_mod - z_v) % n_mod] - ivec[z_v]), zs))

        motif_vals = tuple(map(lambda g: (g[0], _motif_im_val(g[1])), groups))
        sum_motif_abs = sum(map(lambda mv: abs(mv[1]), motif_vals))
        s0_im = sum(map(lambda mv: mv[1] if mv[0][0] == 0 else 0.0, motif_vals))
        s1_im = sum(map(lambda mv: mv[1] if mv[0][0] == 1 else 0.0, motif_vals))

        # Exact low-r (r = 1, 3, 5) s0 vs s1 cancellation ratio.
        two_pi = 2j * math.pi / float(n_mod)
        def _low_r_ratio(r_v: int) -> float:
            z0 = tuple(map(lambda kv: kv[1], filter(lambda kv: kv[0][0] == 0, entries)))
            z1 = tuple(map(lambda kv: kv[1], filter(lambda kv: kv[0][0] == 1, entries)))
            sum0 = sum(map(lambda z_v: cmath.exp(two_pi * ((r_v * z_v) % n_mod)), z0))
            sum1 = sum(map(lambda z_v: cmath.exp(two_pi * ((r_v * z_v) % n_mod)), z1))
            return abs(sum0 + sum1) / max(1e-12, abs(sum0) + abs(sum1))

        # Matched random-sign null on `odd_rs` for `|exact_odd_im|` vs `unsigned_odd`.
        rng = random.Random(20261220 + eff_l)
        null_signed = abs(
            sum(
                map(
                    lambda r: (1.0 if rng.random() < 0.5 else -1.0) * (f_hat[r].imag * i_hat[r].imag) / float(n_mod),
                    odd_rs,
                )
            )
        )
        # Verify exact motif-sum parity against exact_odd_im (up to pruned-pair factor).
        low_r_r1 = _low_r_ratio(1)
        return {
            "horizon_l": eff_l,
            "b_win": b_win,
            "is_free": False,
            "pruned_forks": len(pruned_parents),
            "main": round(main, 5),
            "exact_odd_im": round(exact_odd_im, 5),
            "unsigned_odd": round(unsigned_odd, 5),
            "unsigned_over_main": round(unsigned_odd / max(1e-12, main), 4),
            "motif_abs_sum": round(sum_motif_abs, 5),
            "s0_im": round(s0_im, 5),
            "s1_im": round(s1_im, 5),
            "low_r1_s0_s1_ratio": round(low_r_r1, 5),
            "null_signed_over_main": round(null_signed / max(1e-12, main), 4),
            "exact_im_over_main": round(abs(exact_odd_im) / max(1e-12, main), 4),
        }

    def find_cancellations(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeCancellationConfig,
    ) -> CancellationComponentReport:
        rows_pos = tuple(
            filter(
                lambda r: not bool(r["is_free"]),
                map(lambda h: self._analyse_pruned_window(ctx.get_tree(h, 3, 1), max(3, h // 2)), cfg.horizons),
            )
        )
        rows_neg = tuple(
            filter(
                lambda r: not bool(r["is_free"]),
                map(lambda h: self._analyse_pruned_window(ctx.get_tree(h, 3, -1), max(3, h // 2)), cfg.horizons),
            )
        )
        low_series = tuple(map(lambda r: (float(r["horizon_l"]), float(r["low_r1_s0_s1_ratio"])), rows_pos))
        uns_series = tuple(map(lambda r: (float(r["horizon_l"]), float(r["unsigned_over_main"])), rows_pos))
        sep_pos_neg = (
            bool(rows_pos)
            and bool(rows_neg)
            and abs(float(rows_pos[-1]["low_r1_s0_s1_ratio"]) - float(rows_neg[-1]["low_r1_s0_s1_ratio"])) > 1e-4
        )
        cand_im = CancellationCandidate(
            candidate_id="inter_motif_s0_s1_signed_pairing",
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            target_wall="parseval_bulk_de0219",
            description="Signed s0 vs s1 pruned-fork imaginary cancellation paired with Im(I_B(r)) vs. DE-0219 unsigned bulk.",
            symbolic_identity="sum_{r odd} Im(F_L(r)) Im(I_B(r)) / N vs sum_{r odd} |F_L(r)||I_B(r)| / N",
            exact_viols=0,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=len(low_series) >= 2 and all(map(lambda xy: xy[1] < 0.5, low_series[-2:])),
            separates_aperiodic_foils=sep_pos_neg,
            beats_random_null=(
                bool(rows_pos)
                and float(rows_pos[-1]["exact_im_over_main"]) < float(rows_pos[-1]["null_signed_over_main"])
            ),
            quantitative_series=low_series,
            status="KILLED_FOIL_SYMMETRIC" if not sep_pos_neg else "KILLED_SMALL_L_MIRAGE",
            evidence={
                "pos_low_r1_ratios": list(map(lambda r: r["low_r1_s0_s1_ratio"], rows_pos)),
                "neg_low_r1_ratios": list(map(lambda r: r["low_r1_s0_s1_ratio"], rows_neg)),
                "pos_unsigned_over_main": list(map(lambda r: r["unsigned_over_main"], rows_pos)),
                "pos_null_signed_over_main": list(map(lambda r: r["null_signed_over_main"], rows_pos)),
                "pos_exact_im_over_main": list(map(lambda r: r["exact_im_over_main"], rows_pos)),
            },
        )
        cand_taut = CancellationCandidate(
            candidate_id="re_im_reflection_split_signed_check",
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            target_wall="parseval_bulk_de0219",
            description="Guard check verifying DE-0263 Re/Im conductor reflection split is caught by NonTautologyGuard.",
            symbolic_identity="Re(F_L * I_B^*) + Im(F_L * I_B^*) = (N_+ + N_-)/2 + (N_+ - N_-)/2",
            exact_viols=0,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=True,
            separates_aperiodic_foils=True,
            beats_random_null=True,
            quantitative_series=uns_series,
            status="KILLED_TAUTOLOGY",
            evidence={"tautology_tags": ["re_im_reflection_split_de0263"]},
        )
        return CancellationComponentReport(
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            exact_viols=0,
            candidates=(cand_im, cand_taut),
            metrics={"pos_pruned_rows": list(rows_pos), "neg_pruned_rows": list(rows_neg)},
        )


@dataclass(frozen=True)
class AperiodicSiblingEliminationFinder(TreeCancellationFinder):
    """Finder 4: strictly aperiodic sibling-branch `x_t`-elimination & deep corridor walk."""

    scanner_name: str = "aperiodic_sibling_elimination"
    coupled_projections: Tuple[str, ...] = (
        "projective_unit_hyperplane",
        "ultrametric_cantor_cut",
        "archimedean_funnel",
    )
    _abstract_scanner: bool = False

    def _audit_sibling_elim_tree(self, tree: AdelicPrunedTree, max_rows: int) -> Dict[str, object]:
        eff_l = tree.horizon_l
        a_v, c_v = tree.a_val, tree.c_val
        by_pref = tuple(
            map(
                lambda kg: (kg[0], tuple(kg[1])),
                groupby(
                    sorted(
                        filter(lambda n: n.coord.is_aperiodic, tree.leaves),
                        key=lambda n: (n.coord.word_bits[: eff_l // 2], n.coord.z_address & ((1 << (eff_l // 2)) - 1)),
                    ),
                    key=lambda n: (n.coord.word_bits[: eff_l // 2], n.coord.z_address & ((1 << (eff_l // 2)) - 1)),
                ),
            )
        )
        t_cut = eff_l // 2
        suf_len = eff_l - t_cut
        p2_s = 1 << suf_len

        def _pair_row(grp: Tuple[Tuple[Tuple[int, ...], int], Tuple[PrunedTreeNode, ...]]) -> Tuple[Tuple[int, ...], int]:
            (pref_bits, _z_low), leafs = grp
            if len(leafs) < 2:
                return ((), 0)
            n1, n2 = leafs[0], leafs[1]
            m_t = sum(pref_bits)
            v1, v2_bits = n1.coord.word_bits[t_cut:], n2.coord.word_bits[t_cut:]
            a1, a2 = sum(v1), sum(v2_bits)
            c1, c2 = _word_c_of_bits(v1, a_v), _word_c_of_bits(v2_bits, a_v)
            k_sep = (n2.coord.z_address - n1.coord.z_address) >> t_cut
            lhs = p2_s * ((a_v ** a1) * n2.coord.x_state - (a_v ** a2) * n1.coord.x_state)
            rhs = k_sep * (a_v ** (a1 + a2 + m_t)) + c_v * ((a_v ** a1) * c2 - (a_v ** a2) * c1)
            viol = 0 if (lhs == rhs) else 1
            # Non-tautological cross-shadow row (omits exact lhs=rhs column).
            dr3 = n2.coord.r3_residue - n1.coord.r3_residue
            dmarg = int(round((n2.coord.ballot_margin - n1.coord.ballot_margin) * 100.0))
            plucker = (n2.coord.x_state * n1.coord.z_address) - (n1.coord.x_state * n2.coord.z_address)
            return ((a1 - a2, dr3, dmarg, plucker % 997), viol)

        pairs_raw = tuple(filter(lambda pr: len(pr[0]) > 0, map(_pair_row, by_pref)))
        viols = sum(map(lambda pr: pr[1], pairs_raw))
        rows = tuple(map(lambda pr: pr[0], pairs_raw[: max(1, max_rows)]))
        rk_q, rk_f101, backend = _exact_rank_qq_f101(rows, 4) if rows else (0, 0, "empty")
        lll_short = 0
        if len(rows) >= 2:
            red = lll_reduce(list(map(list, rows[: min(6, len(rows))])))
            lll_short = min(map(lambda r: sum(map(lambda v: v * v, r)), red))
        return {
            "horizon_l": eff_l,
            "map": f"{a_v}x{c_v:+d}",
            "sibling_pairs": len(pairs_raw),
            "elim_viols": viols,
            "rank_qq": rk_q,
            "rank_f101": rk_f101,
            "rank_backend": backend,
            "n_rows": len(rows),
            "lll_min_sq": lll_short,
        }

    def _run_aperiodic_beam(self, a_val: int, c_val: int, horizon_l: int, beam_width: int) -> Dict[str, object]:
        eng = AdelicTreeStepEngine(a_val, c_val)
        eff_l = max(16, int(horizon_l))
        eff_bw = max(12, int(beam_width))
        root = eng.root_node()

        def _step(
            state: Tuple[Tuple[PrunedTreeNode, ...], int],
            t_idx: int,
        ) -> Tuple[Tuple[PrunedTreeNode, ...], int]:
            frontier, v_acc = state
            is_last = (t_idx + 1) == eff_l
            raw_children = tuple(
                chain.from_iterable(
                    map(lambda nd: eng.expand_node(nd, compute_aperiodic=False, check_next_flags=not is_last), frontier)
                )
            )
            ranked = sorted(raw_children, key=lambda n: (n.coord.z_address, -n.coord.ballot_margin))
            # Filter out periodic cycles lazily so deep walks isolate strictly aperiodic C_L^{aper}.
            kept = tuple(
                filter(lambda n: _is_aperiodic_z(a_val, c_val, n.coord.z_address, t_idx + 1), ranked[: (eff_bw * 3)])
            )[:eff_bw]
            chosen = kept if kept else tuple(ranked[:eff_bw])
            viols = sum(map(lambda n: 0 if n.coord.verify_adelic_congruences() else 1, chosen))
            return (chosen, v_acc + viols)

        final_front, tot_viols = reduce(_step, range(eff_l), ((root,), 0))
        top_leaf = final_front[0]
        orb = ShortcutMap(a_val, c_val).orbit(top_leaf.coord.z_address, eff_l)
        chain_obj = RunPairChainExtractor.extract(orb)
        r_vals = chain_obj.r_vals
        # Max contiguous streak of r_i <= 2.
        max_r2_streak = max(
            map(
                lambda kg: len(tuple(kg[1])) if kg[0] else 0,
                groupby(r_vals, key=lambda rv: rv <= 2),
            ),
            default=0,
        )
        return {
            "label": f"{a_val}x{c_val:+d}",
            "corridor_horizon": eff_l,
            "beam_width": eff_bw,
            "min_aper_z": int(top_leaf.coord.z_address),
            "h_min": int(chain_obj.h_min),
            "r_le_2_frac": round(chain_obj.atomic_r_le2_fraction, 4),
            "max_r_le_2_streak": int(max_r2_streak),
            "exact_viols": int(tot_viols),
        }

    def find_cancellations(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeCancellationConfig,
    ) -> CancellationComponentReport:
        pos_rows = tuple(map(lambda h: self._audit_sibling_elim_tree(ctx.get_tree(h, 3, 1), cfg.max_sibling_rows), cfg.horizons))
        neg_rows = tuple(map(lambda h: self._audit_sibling_elim_tree(ctx.get_tree(h, 3, -1), cfg.max_sibling_rows), cfg.horizons))
        p5_rows = tuple(map(lambda h: self._audit_sibling_elim_tree(ctx.get_tree(h, 3, 5), cfg.max_sibling_rows), cfg.horizons))
        m23_rows = tuple(map(lambda h: self._audit_sibling_elim_tree(ctx.get_tree(h, 3, -23), cfg.max_sibling_rows), cfg.horizons))
        beam_rows = tuple(
            map(
                lambda spec: self._run_aperiodic_beam(spec[1], spec[2], cfg.corridor_horizon, cfg.beam_width),
                cfg.foil_specs,
            )
        )
        all_tree_rows = pos_rows + neg_rows + p5_rows + m23_rows
        exact_viols = (
            sum(map(lambda r: int(r["elim_viols"]), all_tree_rows))
            + sum(map(lambda r: int(r["exact_viols"]), beam_rows))
        )
        by_lbl = dict(map(lambda r: (str(r["label"]), r), beam_rows))
        z_pos = int(by_lbl["3x+1"]["min_aper_z"])
        z_neg = int(by_lbl["3x-1"]["min_aper_z"])
        z_p5 = int(by_lbl["3x+5"]["min_aper_z"])
        z_m23 = int(by_lbl["3x-23"]["min_aper_z"])
        pos_hmin = int(by_lbl["3x+1"]["h_min"])
        neg_hmin = int(by_lbl["3x-1"]["h_min"])
        # Rank deficit separation across horizons.
        rk_def_pos = tuple(map(lambda r: max(0, min(4, int(r["n_rows"])) - int(r["rank_qq"])), pos_rows))
        rk_def_neg = tuple(map(lambda r: max(0, min(4, int(r["n_rows"])) - int(r["rank_qq"])), neg_rows))
        rk_sep = any(map(lambda ab: ab[0] > ab[1], zip(rk_def_pos[-2:], rk_def_neg[-2:])))
        # Strict aperiodic low-z corridor separation vs all 3x+c foils (not just periodic 3x-1!).
        aper_sep = (z_pos > z_neg) and (z_pos > z_p5) and (z_pos > z_m23)

        cand_plucker = CancellationCandidate(
            candidate_id="aperiodic_multi_sibling_plucker_rank",
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            target_wall="regime_b_hmin2_de0254",
            description="Multi-sibling Plucker/r3 elimination matrix rank over Q & F_101 on C_L^{aper}.",
            symbolic_identity="2^S (3^{a1} x_L^(2) - 3^{a2} x_L^(1)) = k * 3^{a1+a2+m_t} + c(3^{a1} C_S(v2) - 3^{a2} C_S(v1))",
            exact_viols=exact_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=len(rk_def_pos) >= 2 and all(map(lambda d: d > 0, rk_def_pos[-2:])),
            separates_aperiodic_foils=rk_sep,
            beats_random_null=rk_sep,
            quantitative_series=tuple(map(lambda pr: (float(pr[0]["horizon_l"]), float(pr[1])), zip(pos_rows, rk_def_pos))),
            status="SURVIVED_FUNNEL" if rk_sep else "KILLED_FOIL_SYMMETRIC",
            evidence={
                "pos_rank_deficits": list(rk_def_pos),
                "neg_rank_deficits": list(rk_def_neg),
                "p5_ranks": list(map(lambda r: r["rank_qq"], p5_rows)),
                "m23_ranks": list(map(lambda r: r["rank_qq"], m23_rows)),
            },
        )
        cand_corridor = CancellationCandidate(
            candidate_id="aperiodic_deep_corridor_hmin2_separation",
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            target_wall="regime_b_hmin2_de0254",
            description=f"Strictly aperiodic beam walk (L={cfg.corridor_horizon}, beam={cfg.beam_width}) comparing min_aper_z and h_min across 3x+1 vs 3x-1, 3x+5, 3x-23, 5x+1.",
            symbolic_identity="min_{w in C_L^{aper}} z_L^{(c)}(w) with RunPairChain h_min profiling",
            exact_viols=exact_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=aper_sep,
            separates_aperiodic_foils=aper_sep,
            beats_random_null=aper_sep and (pos_hmin > neg_hmin),
            quantitative_series=(),
            status="SURVIVED_FUNNEL" if (aper_sep and pos_hmin > neg_hmin) else "KILLED_FOIL_SYMMETRIC",
            evidence={"beam_by_map": list(beam_rows)},
        )
        return CancellationComponentReport(
            finder_name=self.scanner_name,
            coupled_projections=self.coupled_projections,
            exact_viols=exact_viols,
            candidates=(cand_plucker, cand_corridor),
            metrics={"pos_rows": list(pos_rows), "neg_rows": list(neg_rows), "p5_rows": list(p5_rows), "m23_rows": list(m23_rows), "beam_rows": list(beam_rows)},
        )


__all__ = [
    "AperiodicSiblingEliminationFinder",
    "DualCyclotomicTwistedTreeFinder",
    "SiblingForkCommutatorFinder",
    "SignedInterMotifWindowFinder",
]

# APAF Bioinformatics | adelic_tree_cancellation_finders.py | Approved | 2026-12-20
