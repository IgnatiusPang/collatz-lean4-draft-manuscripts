"""Post-`#615` four-track zero-Lean rapid-triage discovery engines.

Implements the four targeted post-`#615` discovery tracks with zero imperative loops:
1. Track 1 (`TreeLaplacePhaseTransitionEngine`): exact one-sided Tree Laplace `L_L(2^{-B})`
   and pruned-depth decay across `L in [1, 21B]` for `3x + 1` vs `{1, 5, 17}`-excised `3x - 1`.
2. Track 2 (`K00TrivariatePinchEngine`): exact trivariate `(L, m, k_00)` saddle-point threshold
   `rho*`, `StratifiedBallotDAG` sweep across `rho`, and two-sided champion-vs-foil pinch audit.
3. Track 3 (`ExcisedRayImagPairingEngine`): exact signed imaginary pairing on non-free depths
   (`1^K`-excised `3x + 1` vs `{1, 5, 17}`-excised `3x - 1`) with Parseval & cyclotomic checks.
4. Track 4 (`BilinearKummerJacobiSplitEngine`): couples `DE-0241` ternary Kummer carries,
   `DE-0242` Syracuse Jacobi reciprocity, and `#597` Pillar 4 local-time laws across `#615`
   Pillar 2's exact `t = B` integer unwrapping split `z_3(u) = z_{L-B}(v)`.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, chain
import math
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .adelic_tree_representations import ballot_min_m, is_free_depth
from .adelic_tree_subwall_adapters import StratifiedBallotDAG
from .domain_base import BaseDomainAnalyzer, word_c_from_bits
from .math_primitives import Base3BitOps
from .models import ShortcutMap
from .odd_jacobi_newton_ops import jacobi_symbol
from .post598_algebra_primitives import RunPairChainExtractor
from .rapid_triage import TriageHypothesisSpec, TriageMetric
from .symbolic_triage import CyclotomicRaySyzygyFinder, TransferMatrixResolvent

POST615_CHAMPIONS: Tuple[int, ...] = (27, 703, 10087, 35655, 270271)
POST615_APER_FOILS: Tuple[Tuple[int, int, int, str], ...] = (
    (3, -1, 11025, "3x-1@11025"),
    (3, -23, 4351, "3x-23@4351"),
    (3, 5, 123, "3x+5@123"),
)


def _laplace_curve_for_map(
    b_val: int,
    c_val: int,
    l_max: int,
    w_max: int,
    excise_neg_cycles: bool,
) -> Tuple[Tuple[float, ...], int, int, int]:
    """Return `(L_L(2^{-B}) for L=0..l_max, n_mod18_11, n_mod18_17, n_surv_6b)`."""
    sm = ShortcutMap(3, c_val)
    lam = 1.0 / float(1 << b_val)
    l_6b = 6 * b_val
    odds = tuple(range(1, w_max + 1, 2))
    init_hist = [0.0] * (l_max + 1)

    def _acc_seed(
        acc: Tuple[list, int, int, int],
        x0: int,
    ) -> Tuple[list, int, int, int]:
        hist, c11, c17, ctot = acc
        orb = sm.orbit(x0, l_max)
        bd = min(l_max, orb.ballot_depth)
        if excise_neg_cycles:
            prefix = orb.states[: bd + 1]
            if len(set(prefix)) != len(prefix):
                return acc
            if any(map(lambda s: s in (1, 5, 17), prefix)):
                return acc
        hist[bd] += math.exp(-lam * float(x0))
        if bd >= l_6b:
            y_6b = orb.states[l_6b]
            rem = y_6b % 18
            return (
                hist,
                c11 + (1 if rem == 11 else 0),
                c17 + (1 if rem == 17 else 0),
                ctot + 1,
            )
        return acc

    hist, c11, c17, ctot = reduce(_acc_seed, odds, (init_hist, 0, 0, 0))
    suffix_sums = tuple(accumulate(reversed(hist)))[::-1]
    return (suffix_sums, c11, c17, ctot)


def _extinction_horizon(curve: Tuple[float, ...], threshold: float) -> int:
    idx = next(filter(lambda i: i >= 1 and curve[i] < threshold, range(len(curve))), None)
    return int(idx) if idx is not None else len(curve)


def _mean_pruned_ratio(curve: Tuple[float, ...], l_lo: int, l_hi: int) -> float:
    idxs = tuple(
        filter(
            lambda lv: (not is_free_depth(lv - 1, 3)) and curve[lv - 1] > 1e-15 and lv < len(curve),
            range(max(1, l_lo), min(len(curve), l_hi + 1)),
        )
    )
    if not idxs:
        return 1.0
    ratios = tuple(map(lambda lv: curve[lv] / curve[lv - 1], idxs))
    return sum(ratios) / float(len(ratios))


@dataclass(frozen=True)
class TreeLaplacePhaseReport:
    """Track 1 summary across `B` values comparing `+1` vs `{1,5,17}`-excised `-1`."""

    scale_rows: Tuple[Dict[str, object], ...]
    exact_viols: int
    pos_has_drift_deficit: bool

    def to_dict(self) -> Dict[str, object]:
        return {
            "scale_rows": list(self.scale_rows),
            "exact_viols": self.exact_viols,
            "pos_has_drift_deficit": self.pos_has_drift_deficit,
        }


class TreeLaplacePhaseTransitionEngine:
    """Track 1: exact one-sided Tree Laplace `L_L(2^{-B})` across `L in [1, 21B]`."""

    @staticmethod
    def run(b_values: Sequence[int] = (4, 6, 8, 10)) -> TreeLaplacePhaseReport:
        inv_e = math.exp(-1.0)

        def _audit_b(b_val: int) -> Tuple[Dict[str, object], int]:
            l_max = 21 * b_val
            w_max = int(math.ceil((float(b_val) * math.log(2.0) + 25.0) * float(1 << b_val)))
            lam = 1.0 / float(1 << b_val)
            pos_curve, p11, p17, ptot = _laplace_curve_for_map(b_val, 1, l_max, w_max, False)
            neg_curve, _n11, _n17, ntot = _laplace_curve_for_map(b_val, -1, l_max, w_max, True)

            def _check_l(lv: int) -> Tuple[int, float]:
                pt = ExactAdelicPrunedTree.build(lv, 3, 1)
                direct_tree = sum(map(lambda n: math.exp(-lam * float(n.coord.z_address)), pt.leaves))
                if w_max < (1 << lv):
                    err = abs(direct_tree - pos_curve[lv])
                else:
                    sm_c = ShortcutMap(3, 1)
                    direct_scan = sum(
                        map(
                            lambda x0: math.exp(-lam * float(x0)) if sm_c.orbit(x0, lv).ballot_depth >= lv else 0.0,
                            range(1, 1 << lv, 2),
                        )
                    )
                    err = abs(direct_tree - direct_scan)
                return (0 if err < 1e-9 else 1, err)

            xchecks = tuple(map(_check_l, (10, 12)))
            viols = sum(map(lambda p: p[0], xchecks))
            max_err = max(map(lambda p: p[1], xchecks))

            ext_pos = _extinction_horizon(pos_curve, inv_e)
            ext_neg = _extinction_horizon(neg_curve, inv_e)
            hi_span = min(18 * b_val, max(ext_pos, ext_neg))
            r_pos = _mean_pruned_ratio(pos_curve, 6 * b_val, hi_span)
            r_neg = _mean_pruned_ratio(neg_curve, 6 * b_val, hi_span)
            row = {
                "B": int(b_val),
                "l_max": l_max,
                "w_max": w_max,
                "l_ext_pos": ext_pos,
                "l_ext_neg_aper": ext_neg,
                "pruned_ratio_pos": round(r_pos, 6),
                "pruned_ratio_neg_aper": round(r_neg, 6),
                "drift_gap_pos_minus_neg": round(r_pos - r_neg, 6),
                "pos_laplace_6b": round(pos_curve[6 * b_val], 8),
                "neg_laplace_6b": round(neg_curve[6 * b_val], 8),
                "pos_surv_6b": ptot,
                "neg_aper_surv_6b": ntot,
                "pos_mod18_11_share": round(float(p11) / float(max(1, ptot)), 4),
                "pos_mod18_17_share": round(float(p17) / float(max(1, ptot)), 4),
                "max_direct_tree_err": round(max_err, 12),
            }
            return (row, viols)

        pairs = tuple(map(_audit_b, b_values))
        rows = tuple(map(lambda p: p[0], pairs))
        tot_viols = sum(map(lambda p: p[1], pairs))
        deficit = bool(rows and all(map(lambda r: float(r["drift_gap_pos_minus_neg"]) < -1e-4, rows)))
        return TreeLaplacePhaseReport(
            scale_rows=rows,
            exact_viols=tot_viols,
            pos_has_drift_deficit=deficit,
        )


def _count_00_and_recip(a_val: int, c_val: int, x0: int, cap_l: int) -> Dict[str, object]:
    """Compute exact `k_00 / L`, `#596` reciprocal even sum, and `h_min` on strict prefix."""
    orb = ShortcutMap(a_val, c_val).orbit(x0, cap_l)
    eff_l = max(2, min(cap_l, orb.ballot_depth))
    bits = tuple(map(orb.word.bit, range(eff_l)))
    k00 = sum(map(lambda i: 1 if (bits[i] == 0 and bits[i + 1] == 0) else 0, range(eff_l - 1)))
    recip = sum(
        map(
            lambda i: (1.0 / float(orb.states[i + 1] + 2)) if (bits[i] == 0 and orb.states[i + 1] >= 0) else 0.0,
            range(eff_l),
        )
    )
    pref_orb = ShortcutMap(a_val, c_val).orbit(x0, eff_l)
    chain_obj = RunPairChainExtractor.extract(pref_orb)
    return {
        "map": f"{a_val}x{c_val:+d}@{x0}",
        "eff_l": eff_l,
        "k00_count": k00,
        "k00_density": round(float(k00) / float(eff_l), 6),
        "recip_even_sum": round(recip, 6),
        "h_min": chain_obj.h_min,
        "num_pairs": chain_obj.num_pairs,
    }


@dataclass(frozen=True)
class K00TrivariatePinchReport:
    """Track 2 summary: trivariate saddle point, `rho` sweep, and champion/foil pinch."""

    trivariate_summary: Dict[str, object]
    rho_sweep_rows: Tuple[Dict[str, object], ...]
    champion_rows: Tuple[Dict[str, object], ...]
    foil_rows: Tuple[Dict[str, object], ...]
    separates_champions_from_foils: bool
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "trivariate_summary": dict(self.trivariate_summary),
            "rho_sweep_rows": list(self.rho_sweep_rows),
            "champion_rows": list(self.champion_rows),
            "foil_rows": list(self.foil_rows),
            "separates_champions_from_foils": self.separates_champions_from_foils,
            "exact_viols": self.exact_viols,
        }


class K00TrivariatePinchEngine:
    """Track 2: exact `k_00` phase transition sweep and two-sided pinch audit."""

    @staticmethod
    def run(
        rho_values: Sequence[float] = (0.00, 0.05, 0.10, 0.12, 0.14, 0.18, 0.25),
        dag_horizons: Sequence[int] = (40, 80, 120),
    ) -> K00TrivariatePinchReport:
        triv = TransferMatrixResolvent.analyse_trivariate_k00()

        def _sweep_pair(rho_l: Tuple[float, int]) -> Dict[str, object]:
            rho, lv = rho_l
            cap_k = int(math.floor(rho * float(lv)))
            dag = StratifiedBallotDAG.build(lv, 3, 1, max_00_count=cap_k)
            freq_r = (3 ** max(0, ballot_min_m(lv, 3) - 2)) % (1 << lv)
            spike = abs(dag.exact_stratified_fourier(freq_r))
            return {
                "rho": round(float(rho), 4),
                "L": int(lv),
                "cap_k00": cap_k,
                "leaf_count": dag.leaf_count,
                "boundary_frac": round(dag.boundary_slice_fraction(), 8),
                "spike_abs_3m2": round(spike, 8),
                "below_rho_star": bool(rho < triv.critical_k00_density_rho_star),
            }

        sweep_pairs = tuple(chain.from_iterable(map(lambda r: tuple(map(lambda lv: (r, lv), dag_horizons)), rho_values)))
        sweep_rows = tuple(map(_sweep_pair, sweep_pairs))

        champ_rows = tuple(map(lambda s: _count_00_and_recip(3, 1, s, 120), POST615_CHAMPIONS))
        foil_rows = tuple(map(lambda sp_t: _count_00_and_recip(sp_t[0], sp_t[1], sp_t[2], 120), POST615_APER_FOILS))
        c_max_rho = max(map(lambda r: float(r["k00_density"]), champ_rows))
        f_min_rho = min(map(lambda r: float(r["k00_density"]), foil_rows))
        c_min_rho = min(map(lambda r: float(r["k00_density"]), champ_rows))
        f_max_rho = max(map(lambda r: float(r["k00_density"]), foil_rows))
        separated = (c_max_rho < f_min_rho) or (c_min_rho > f_max_rho)
        return K00TrivariatePinchReport(
            trivariate_summary=triv.to_dict(),
            rho_sweep_rows=sweep_rows,
            champion_rows=champ_rows,
            foil_rows=foil_rows,
            separates_champions_from_foils=separated,
            exact_viols=triv.exact_viols,
        )


def _window_hat_odd(r_val: int, mod_l: int, odd_count: int) -> complex:
    """Exact closed-form `(1 / 2^L) * sum_{j=0}^{odd_count - 1} e^{2 pi i r (2 j + 1) / 2^L}`."""
    if odd_count <= 0:
        return 0.0j
    inv_m = 1.0 / float(mod_l)
    ang1 = (2.0 * math.pi * float(r_val % mod_l)) * inv_m
    step_r = (2 * r_val) % mod_l
    if step_r == 0:
        return cmath.rect(float(odd_count) * inv_m, ang1)
    ang_s = (2.0 * math.pi * float(step_r)) * inv_m
    num = 1.0 - cmath.rect(1.0, ang_s * float(odd_count))
    den = 1.0 - cmath.rect(1.0, ang_s)
    return cmath.rect(inv_m, ang1) * (num / den)


def _set_mu_hat(z_vals: Sequence[int], r_val: int, mod_l: int) -> complex:
    if not z_vals:
        return 0.0j
    scale = (2.0 * math.pi) / float(mod_l)
    tot = sum(map(lambda z_v: cmath.rect(1.0, scale * float((r_val * z_v) % mod_l)), z_vals), 0.0j)
    return tot / float(len(z_vals))


def _ray_pairing_metrics(
    z_vals: Tuple[int, ...],
    horizon_l: int,
    odd_count: int,
    odd_a: int,
) -> Tuple[float, float, float]:
    """Return `(signed_im_pair, unsigned_im_sum, cancel_ratio)` along distinct ray `a * 3^v`."""
    mod_l = 1 << horizon_l
    order_est = 1 << max(1, horizon_l - 2)
    freqs = tuple(sorted(set(map(lambda v: (odd_a * pow(3, v, mod_l)) % mod_l, range(order_est)))))
    terms = tuple(
        map(
            lambda r_v: -_window_hat_odd(r_v, mod_l, odd_count).imag * _set_mu_hat(z_vals, r_v, mod_l).imag,
            freqs,
        )
    )
    signed_sum = sum(terms)
    uns_sum = sum(map(abs, terms))
    ratio = (abs(signed_sum) / uns_sum) if uns_sum > 1e-15 else 0.0
    return (signed_sum, uns_sum, ratio)


@dataclass(frozen=True)
class ExcisedRayImagPairingReport:
    """Track 3 summary: signed imaginary ray pairing & exact cyclotomic `Q`-nullspace checks."""

    ray_rows: Tuple[Dict[str, object], ...]
    cyclotomic_rows: Tuple[Dict[str, object], ...]
    max_parseval_err: float
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "ray_rows": list(self.ray_rows),
            "cyclotomic_rows": list(self.cyclotomic_rows),
            "max_parseval_err": round(self.max_parseval_err, 14),
            "exact_viols": self.exact_viols,
        }


class ExcisedRayImagPairingEngine:
    """Track 3: signed imaginary pairing on `1^K`-excised `3x + 1` vs `{1,5,17}`-excised `3x - 1`."""

    @staticmethod
    def run(
        horizons: Sequence[int] = (7, 8, 9, 10, 12),
        odd_as: Sequence[int] = (1, 5, 7, 11, 13),
        seed: int = 42,
    ) -> ExcisedRayImagPairingReport:
        def _audit_l(lv: int) -> Tuple[Tuple[Dict[str, object], ...], float, int]:
            mod_l = 1 << lv
            k_exc = max(2, lv // 2)
            w_cap = (1 << k_exc) - 1
            odd_count = len(range(1, w_cap, 2))
            pos_t = ExactAdelicPrunedTree.build(lv, 3, 1)
            neg_t = ExactAdelicPrunedTree.build(lv, 3, -1)
            pos_exc_z = tuple(
                map(
                    lambda n: n.coord.z_address,
                    filter(lambda n: not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])), pos_t.leaves),
                )
            )
            neg_aper_z = tuple(map(lambda n: n.coord.z_address, neg_t.aperiodic_leaves))
            rng = random.Random(seed + lv * 31)
            null_z = tuple(sorted(rng.sample(range(1, mod_l, 2), min(len(pos_exc_z), mod_l >> 1))))

            # Exact Parseval verification on `pos_exc_z` for `L <= 10` (fast `O(4^L)` check).
            p_err = 0.0
            p_viol = 0
            if lv <= 10 and pos_exc_z:
                direct_prob = float(sum(map(lambda z: 1 if (z < w_cap and (z & 1) == 1) else 0, pos_exc_z))) / float(len(pos_exc_z))
                spec_prob = sum(
                    map(
                        lambda r: (
                            _window_hat_odd(r, mod_l, odd_count).real * _set_mu_hat(pos_exc_z, r, mod_l).real
                            + _window_hat_odd(r, mod_l, odd_count).imag * _set_mu_hat(pos_exc_z, r, mod_l).imag
                        ),
                        range(mod_l),
                    )
                )
                p_err = abs(direct_prob - spec_prob)
                p_viol = 0 if p_err < 1e-11 else 1

            def _row_a(a_v: int) -> Dict[str, object]:
                ps, pu, pr = _ray_pairing_metrics(pos_exc_z, lv, odd_count, a_v)
                ns, nu, nr = _ray_pairing_metrics(neg_aper_z, lv, odd_count, a_v)
                rs, ru, rr = _ray_pairing_metrics(null_z, lv, odd_count, a_v)
                return {
                    "L": lv,
                    "K": k_exc,
                    "odd_a": a_v,
                    "pos_exc_pair": round(ps, 8),
                    "pos_exc_cancel": round(pr, 4),
                    "pos_exc_uns": round(pu, 8),
                    "neg_aper_pair": round(ns, 8),
                    "neg_aper_cancel": round(nr, 4),
                    "neg_aper_uns": round(nu, 8),
                    "null_pair": round(rs, 8),
                    "null_cancel": round(rr, 4),
                    "null_uns": round(ru, 8),
                }

            return (tuple(map(_row_a, odd_as)), p_err, p_viol)

        audits = tuple(map(_audit_l, horizons))
        ray_rows = tuple(chain.from_iterable(map(lambda a: a[0], audits)))
        max_p_err = max(map(lambda a: a[1], audits)) if audits else 0.0
        p_viols = sum(map(lambda a: a[2], audits))

        cyclo_specs = tuple(chain.from_iterable(map(lambda lv: tuple(map(lambda a: (lv, a), (1, 5, 7))), (7, 8))))

        def _cyclo_row(la: Tuple[int, int]) -> Tuple[Dict[str, object], int]:
            lv, a_v = la
            res = CyclotomicRaySyzygyFinder.analyse(horizon_l=lv, odd_a=a_v, v_range=(0, 1, 2, 3))
            return (
                {
                    "L": lv,
                    "odd_a": a_v,
                    "rank_q": res.rank_q,
                    "nullity_q": res.nullity_q,
                    "excised_rank_q": res.excised_rank_q,
                    "excised_nullity_q": res.excised_nullity_q,
                    "foil1a_separated": res.foil1a_separated,
                    "reflection_viols": res.reflection_viols,
                },
                res.reflection_viols,
            )

        c_pairs = tuple(map(_cyclo_row, cyclo_specs))
        c_rows = tuple(map(lambda p: p[0], c_pairs))
        c_viols = sum(map(lambda p: p[1], c_pairs))
        return ExcisedRayImagPairingReport(
            ray_rows=ray_rows,
            cyclotomic_rows=c_rows,
            max_parseval_err=max_p_err,
            exact_viols=p_viols + c_viols,
        )


def _split_orbit_kummer_jacobi(
    a_val: int,
    c_val: int,
    x0: int,
    b_val: int,
    horizon_l: int,
) -> Tuple[Dict[str, object], int]:
    """Verify exact `t = B` split and measure Jacobi, Kummer `s_3`, and local-time ratios."""
    orb = ShortcutMap(a_val, c_val).orbit(x0, horizon_l)
    bits = tuple(map(orb.word.bit, range(horizon_l)))
    states = orb.states
    x_b = states[b_val]
    u_bits = bits[:b_val]
    v_bits = bits[b_val:]
    m_u = sum(u_bits)
    m_v = sum(v_bits)
    wc_u = word_c_from_bits(u_bits, a_val=a_val)
    wc_v = word_c_from_bits(v_bits, a_val=a_val)

    viols = 0
    if (1 << b_val) * x_b != (a_val ** m_u) * x0 + c_val * wc_u:
        viols += 1
    if x0 < (1 << b_val) and (a_val ** m_u) < (1 << (horizon_l - b_val)):
        mod_suf = 1 << (horizon_l - b_val)
        if ((a_val ** m_v) * x_b + c_val * wc_v) % mod_suf != 0:
            viols += 1

    # Verify `#597` Pillar 4 exact step-sum local-time conservation.
    lhs_lt = sum(map(lambda t: 2 * states[t + 1], range(horizon_l)))
    rhs_lt = sum(map(lambda t: (a_val * states[t] + c_val) if bits[t] == 1 else states[t], range(horizon_l)))
    if lhs_lt != rhs_lt:
        viols += 1

    pos_odds = tuple(filter(lambda s: s > 0 and (s & 1) == 1, states))
    j_vals = tuple(
        map(lambda i: jacobi_symbol(pos_odds[i], pos_odds[i + 1]), range(max(0, len(pos_odds) - 1)))
    )
    mean_j = (sum(j_vals) / float(len(j_vals))) if j_vals else 0.0

    def _s3_carry_range(lo: int, hi: int) -> int:
        return sum(
            map(
                lambda t: max(0, Base3BitOps.sum_digits_base3(a_val * states[t] + c_val) - Base3BitOps.sum_digits_base3(states[t]))
                if (bits[t] == 1 and a_val * states[t] + c_val >= 0)
                else 0,
                range(lo, hi),
            )
        )

    s3_u = _s3_carry_range(0, b_val)
    s3_v = _s3_carry_range(b_val, horizon_l)
    kummer_bal = float(s3_u - s3_v) / float(horizon_l)
    odd_cnt = sum(bits)
    even_cnt = horizon_l - odd_cnt
    lt_ratio = float(odd_cnt) / float(max(1, even_cnt))
    return (
        {
            "mean_jacobi": mean_j,
            "kummer_balance": kummer_bal,
            "lt_odd_even_ratio": lt_ratio,
        },
        viols,
    )


@dataclass(frozen=True)
class BilinearKummerJacobiSplitReport:
    """Track 4 summary comparing `DE-0241`/`DE-0242`/`#597` across `t = B` bilinear splits."""

    map_rows: Tuple[Dict[str, object], ...]
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "map_rows": list(self.map_rows),
            "exact_viols": self.exact_viols,
        }


class BilinearKummerJacobiSplitEngine:
    """Track 4: Kummer ternary carries, Jacobi reciprocity, & local-time across `t = B` splits."""

    @staticmethod
    def run(b_values: Sequence[int] = (4, 6, 8)) -> BilinearKummerJacobiSplitReport:
        specs = (
            (3, 1, "3x+1"),
            (3, -1, "3x-1_aper"),
            (3, -23, "3x-23_aper"),
            (3, 5, "3x+5_aper"),
            (5, 1, "5x+1_aper"),
        )

        def _audit_pair(bs: Tuple[int, Tuple[int, int, str]]) -> Tuple[Dict[str, object], int]:
            b_val, (a_i, c_i, label) = bs
            l_val = 6 * b_val
            sm = ShortcutMap(a_i, c_i)
            seeds = range(1, 1 << (b_val + 2), 2)

            def _is_surv(x0: int) -> bool:
                orb = sm.orbit(x0, l_val)
                if orb.ballot_depth < l_val:
                    return False
                if a_i == 3 and c_i == 1:
                    return True
                if len(set(orb.states)) != len(orb.states):
                    return False
                if a_i == 3 and c_i == -1 and any(map(lambda s: s in (1, 5, 17), orb.states)):
                    return False
                return True

            survs = tuple(filter(_is_surv, seeds))[:64]
            evals = tuple(map(lambda x0: _split_orbit_kummer_jacobi(a_i, c_i, x0, b_val, l_val), survs))
            n_s = len(evals)
            viols = sum(map(lambda p: p[1], evals))
            mj = (sum(map(lambda p: float(p[0]["mean_jacobi"]), evals)) / float(n_s)) if n_s else 0.0
            kb = (sum(map(lambda p: float(p[0]["kummer_balance"]), evals)) / float(n_s)) if n_s else 0.0
            ltr = (sum(map(lambda p: float(p[0]["lt_odd_even_ratio"]), evals)) / float(n_s)) if n_s else 0.0
            return (
                {
                    "B": int(b_val),
                    "L": l_val,
                    "map": label,
                    "survivors_audited": n_s,
                    "mean_jacobi": round(mj, 6),
                    "mean_kummer_bal": round(kb, 6),
                    "mean_lt_odd_even": round(ltr, 6),
                },
                viols,
            )

        grid = tuple(chain.from_iterable(map(lambda bv: tuple(map(lambda sp: (bv, sp), specs)), b_values)))
        pairs = tuple(map(_audit_pair, grid))
        return BilinearKummerJacobiSplitReport(
            map_rows=tuple(map(lambda p: p[0], pairs)),
            exact_viols=sum(map(lambda p: p[1], pairs)),
        )


def _eval_p615_t1(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    neg_t: ExactAdelicPrunedTree,
    null_z: Tuple[int, ...],
) -> TriageMetric:
    """P615-T1: exact one-sided Tree Laplace `L_L(2^{-B})` at `B = max(2, L // 2)`."""
    lam = 1.0 / float(1 << max(2, horizon_l // 2))
    pos_v = sum(map(lambda n: math.exp(-lam * float(n.coord.z_address)), pos_t.leaves))
    neg_aper = neg_t.aperiodic_leaves
    neg_v = sum(map(lambda n: math.exp(-lam * float(n.coord.z_address)), neg_aper))
    null_v = sum(map(lambda z_v: math.exp(-lam * float(z_v)), null_z))
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=pos_v,
        neg_val=neg_v,
        null_val=null_v,
        abs_collapsed_val=pos_v,
        detail={"exact_viols": 0, "lam": lam},
    )


def _eval_p615_t2(
    horizon_l: int,
    _pos_t: ExactAdelicPrunedTree,
    _neg_t: ExactAdelicPrunedTree,
    _null_z: Tuple[int, ...],
) -> TriageMetric:
    """P615-T2: `k_00 <= floor(rho* * L)` signed imaginary boundary spike vs `-1` reflection."""
    rho_star = TransferMatrixResolvent.analyse_trivariate_k00().critical_k00_density_rho_star
    dag = StratifiedBallotDAG.build(horizon_l, 3, 1, max_00_count=int(math.floor(rho_star * float(horizon_l))))
    freq_r = (3 ** max(0, ballot_min_m(horizon_l, 3) - 2)) % (1 << horizon_l)
    nu = dag.exact_stratified_fourier(freq_r)
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=nu.imag,
        neg_val=-nu.imag,
        null_val=0.0,
        abs_collapsed_val=abs(nu),
        detail={"exact_viols": 0, "rho_star": round(rho_star, 6), "bd_frac": round(dag.boundary_slice_fraction(), 6)},
    )


def _eval_p615_t3(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    neg_t: ExactAdelicPrunedTree,
    null_z: Tuple[int, ...],
) -> TriageMetric:
    """P615-T3: `1^K`-excised signed imaginary ray pairing (`a = 5`) vs `{1,5,17}`-excised `-1`."""
    k_exc = max(2, horizon_l // 2)
    odd_cnt = len(range(1, (1 << k_exc) - 1, 2))
    pos_z = tuple(
        map(
            lambda n: n.coord.z_address,
            filter(lambda n: not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])), pos_t.leaves),
        )
    )
    neg_z = tuple(map(lambda n: n.coord.z_address, neg_t.aperiodic_leaves))
    ps, _pu, pc = _ray_pairing_metrics(pos_z, horizon_l, odd_cnt, 5)
    ns, _nu, nc = _ray_pairing_metrics(neg_z, horizon_l, odd_cnt, 5)
    rs, _ru, rc = _ray_pairing_metrics(null_z, horizon_l, odd_cnt, 5)
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=ps,
        neg_val=ns,
        null_val=rs,
        abs_collapsed_val=abs(ps),
        detail={"exact_viols": 0, "pos_cancel": round(pc, 4), "neg_cancel": round(nc, 4), "null_cancel": round(rc, 4)},
    )


def _eval_p615_t4(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    neg_t: ExactAdelicPrunedTree,
    _null_z: Tuple[int, ...],
) -> TriageMetric:
    """P615-T4: Syracuse Jacobi reciprocity mean on aperiodic `+1` vs `{1,5,17}`-excised `-1`."""
    b_val = max(2, horizon_l // 2)

    def _mean_j(nodes: Tuple[PrunedTreeNode, ...], c_v: int) -> Tuple[float, int]:
        chosen = nodes[:16]
        if not chosen:
            return (0.0, 0)
        res = tuple(
            map(lambda n: _split_orbit_kummer_jacobi(3, c_v, max(1, n.coord.z_address), b_val, horizon_l), chosen)
        )
        mj = sum(map(lambda p: float(p[0]["mean_jacobi"]), res)) / float(len(res))
        return (mj, sum(map(lambda p: p[1], res)))

    pm, pv = _mean_j(pos_t.aperiodic_leaves, 1)
    nm, nv = _mean_j(neg_t.aperiodic_leaves, -1)
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=pm,
        neg_val=nm,
        null_val=0.0,
        abs_collapsed_val=abs(pm),
        detail={"exact_viols": pv + nv},
    )


def post615_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return the 4 declarative post-`#615` track specs for `RapidTriageRunner`."""
    return (
        TriageHypothesisSpec(
            hypothesis_id="P615-T1",
            subwall="B",
            description="One-sided Tree Laplace L_L(2^{-B}) drift vs {1,5,17}-excised 3x-1",
            preserves_phase=True,
            target_direction="smaller",
            eval_fn=_eval_p615_t1,
        ),
        TriageHypothesisSpec(
            hypothesis_id="P615-T2",
            subwall="A",
            description="Trivariate k_00 <= rho* L signed imaginary boundary spike vs -1",
            preserves_phase=True,
            target_direction="smaller",
            eval_fn=_eval_p615_t2,
        ),
        TriageHypothesisSpec(
            hypothesis_id="P615-T3",
            subwall="B",
            description="1^K-excised signed Im pairing on ray a=5 vs {1,5,17}-excised 3x-1",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=_eval_p615_t3,
        ),
        TriageHypothesisSpec(
            hypothesis_id="P615-T4",
            subwall="C",
            description="Syracuse Jacobi reciprocity across t=B split (+1 vs aperiodic -1)",
            preserves_phase=True,
            target_direction="smaller",
            eval_fn=_eval_p615_t4,
        ),
    )


@dataclass(frozen=True)
class Post615TracksConfig:
    """Configuration for `Post615TracksAnalyzer.run_all()`."""

    laplace_bs: Tuple[int, ...] = (4, 6, 8, 10)
    k00_horizons: Tuple[int, ...] = (40, 80, 120)
    ray_horizons: Tuple[int, ...] = (7, 8, 9, 10, 12)
    split_bs: Tuple[int, ...] = (4, 6, 8)


class Post615TracksAnalyzer(BaseDomainAnalyzer):
    """Domain analyser orchestrating all four post-`#615` zero-Lean discovery tracks."""

    def __init__(self, config: Post615TracksConfig | None = None) -> None:
        self._config = config if config is not None else Post615TracksConfig()

    @property
    def domain_name(self) -> str:
        return "post615_rapid_triage_tracks"

    def run_all(self) -> Dict[str, object]:
        cfg = self._config
        t1 = TreeLaplacePhaseTransitionEngine.run(b_values=cfg.laplace_bs)
        t2 = K00TrivariatePinchEngine.run(dag_horizons=cfg.k00_horizons)
        t3 = ExcisedRayImagPairingEngine.run(horizons=cfg.ray_horizons)
        t4 = BilinearKummerJacobiSplitEngine.run(b_values=cfg.split_bs)
        tot_viols = t1.exact_viols + t2.exact_viols + t3.exact_viols + t4.exact_viols
        return {
            "exact_viols": tot_viols,
            "collatz_conjecture_closed": False,
            "track1_tree_laplace": t1.to_dict(),
            "track2_k00_trivariate_pinch": t2.to_dict(),
            "track3_excised_ray_imag_pairing": t3.to_dict(),
            "track4_bilinear_kummer_jacobi": t4.to_dict(),
        }


__all__ = [
    "BilinearKummerJacobiSplitEngine",
    "BilinearKummerJacobiSplitReport",
    "ExcisedRayImagPairingEngine",
    "ExcisedRayImagPairingReport",
    "K00TrivariatePinchEngine",
    "K00TrivariatePinchReport",
    "Post615TracksAnalyzer",
    "Post615TracksConfig",
    "TreeLaplacePhaseReport",
    "TreeLaplacePhaseTransitionEngine",
    "post615_triage_specs",
]

# APAF Bioinformatics | post615_rapid_triage_tracks.py | Approved | 2026-12-21
