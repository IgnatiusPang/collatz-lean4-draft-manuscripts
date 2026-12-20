"""External-mine zero-Lean rapid-triage engines for post-`#615` / post-`DE-0275` walls.

Implements three clean-room, loop-free OOP discovery tracks extracted from external preprints
(treated strictly as unreviewed idea sources, never imported as axioms):
1. Track E1 (`CyclotomicTwoAdicRatioEngine`, inspired by `openai/math` Family `179`):
   exact `(1 + i)`-adic valuations and alternating `C_4 x C_{q_0}` character-ratio products
   `Delta(g) / Delta(c)` on `1^K`-excised `3x + 1` vs `{1, 5, 17}`-excised `3x - 1` and
   matched random `3 mod 4` controls.
2. Track E2 (`SpectralHeightIntervalEngine`, inspired by `openai/math` Family `385d`):
   numerical Theorem 2.1 + Theorem 3.1 two-layer `p`-adic spectral height evaluator on
   inhomogeneous ordered `{2, 3}`-unit run-pair chains inside `#594`'s aperiodic tube
   (distinct from `DE-0169`'s homogeneous cycle equation).
3. Track E3 (`DualLatticeAndTreeCapacityEngine`, inspired by `anthropics/formal-math`
   `lattices/` Paper 3 and `openai/math` Family `229b`):
   - E3a: multi-cut (`m in {3, 4, 5}`) inhomogeneous shift-lattice exact dual-basis
     Gaussian-mass distinguisher (`cos` symmetric and `sin` odd channels).
   - E3b: rescaled `O(L^2)` deterministic-tree `L^3` edge-resistance capacity
     `Cap_{3, lambda}(T)` on `k_00`-stratified `StratifiedBallotDAG` subshifts around
     `DE-0275`'s exact Markov critical density `rho* = 0.0956425305`.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain, combinations
import math
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .adelic_tree_subwall_adapters import StratifiedBallotDAG
from .domain_base import word_c_from_bits
from .grid2d import v2, v3
from .models import ShortcutMap
from .post598_algebra_primitives import RunPairChainExtractor
from .probes import lll_reduce
from .round_triage_common import CANONICAL_APER_FOILS_3, CANONICAL_CHAMPIONS_5
from .symbolic_triage import TransferMatrixResolvent

E_CHAMPIONS: Tuple[int, ...] = CANONICAL_CHAMPIONS_5
E_APER_FOILS: Tuple[Tuple[int, int, int, str], ...] = CANONICAL_APER_FOILS_3


def v_one_plus_i(re_i: int, im_i: int) -> int:
    """Exact `(1 + i)`-adic valuation of a Gaussian integer `re_i + i * im_i`."""
    norm = re_i * re_i + im_i * im_i
    return 999 if norm == 0 else v2(norm)


def _poly_mod_cyclotomic_add(
    coeffs: Tuple[Tuple[int, int], ...],
    exp_idx: int,
    gi: Tuple[int, int],
    prime_p: int,
) -> Tuple[Tuple[int, int], ...]:
    """Accumulate `gi * rho_p^{exp_idx}` into reduced basis `1, rho_p, ..., rho_p^{p-2}`."""
    r = exp_idx % prime_p
    if r < prime_p - 1:
        re0, im0 = coeffs[r]
        return coeffs[:r] + ((re0 + gi[0], im0 + gi[1]),) + coeffs[r + 1 :]
    return tuple(map(lambda pair: (pair[0] - gi[0], pair[1] - gi[1]), coeffs))


def _min_v_one_plus_i_poly(coeffs: Tuple[Tuple[int, int], ...]) -> int:
    """Minimum `(1 + i)`-adic valuation across Gaussian-integer cyclotomic coefficients."""
    vals = tuple(filter(lambda v: v < 999, map(lambda c: v_one_plus_i(c[0], c[1]), coeffs)))
    return min(vals) if vals else 999


def c4_cq_ratio_stats(
    pairs: Sequence[Tuple[int, int]],
    q0: int,
    prime_factors: Tuple[int, ...],
) -> Dict[str, object]:
    """Evaluate `C_4 x C_{q0}` (`mod 8` grading `j=(z-1)/2 mod 4`) ratios and `Delta(g)/Delta(c)`."""
    if not pairs:
        return {"n_leaves": 0, "v_c0": 999, "v_diff0": 999, "v_L0": 999, "delta_abs_err": 0.0, "delta_phase": 0.0, "g_over_c_abs": 0.0, "g_over_c_im": 0.0, "mod4_g_eq_neg_ic_ok": True}
    gi_lut = ((1, 0), (0, 1), (-1, 0), (0, -1))
    d_lut = (1, -1, 1, -1)

    # Check exact mod 4 identity: Z_4 = i^{z mod 4} yields g4 = -i*c4 for 3 mod 4, +i*c4 for 1 mod 4
    c_mod4 = sum(map(lambda _p: 1, pairs))
    g4_re = sum(map(lambda p: gi_lut[p[0] % 4][0], pairs))
    g4_im = sum(map(lambda p: gi_lut[p[0] % 4][1], pairs))
    first_m4 = pairs[0][0] % 4
    all_same_m4 = all(map(lambda p: (p[0] % 4) == first_m4, pairs))
    mod4_ok = (not all_same_m4) or (
        (first_m4 == 3 and g4_re == 0 and g4_im == -c_mod4)
        or (first_m4 == 1 and g4_re == 0 and g4_im == c_mod4)
    )

    # Exact integer C_4 x C_p evaluations for S = empty and single prime p
    zero_c0 = (0, 0)

    def _acc_s_empty(acc: Tuple[Tuple[int, int], Tuple[int, int]], pz: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        c_a, g_a = acc
        j_v = ((pz[0] - 1) // 2) % 4
        gv = gi_lut[j_v]
        return ((c_a[0] + 1, c_a[1]), (g_a[0] + gv[0], g_a[1] + gv[1]))

    c0, g0 = reduce(_acc_s_empty, pairs, (zero_c0, zero_c0))
    v_c0 = v_one_plus_i(c0[0], c0[1])
    v_diff0 = v_one_plus_i(g0[0] - c0[0], g0[1] - c0[1])
    v_L0 = (v_diff0 - v_c0 - 1) if (v_c0 < 999 and v_diff0 < 999) else 999

    p_first = prime_factors[0]
    zero_poly = ((0, 0),) * (p_first - 1)

    def _acc_poly(
        acc: Tuple[Tuple[Tuple[int, int], ...], Tuple[Tuple[int, int], ...]],
        pz: Tuple[int, int],
    ) -> Tuple[Tuple[Tuple[int, int], ...], Tuple[Tuple[int, int], ...]]:
        cp, gp = acc
        j_v = ((pz[0] - 1) // 2) % 4
        r_p = pz[1] % p_first
        return (
            _poly_mod_cyclotomic_add(cp, r_p, (1, 0), p_first),
            _poly_mod_cyclotomic_add(gp, r_p, gi_lut[j_v], p_first),
        )

    cp, gp = reduce(_acc_poly, pairs, (zero_poly, zero_poly))
    diff_p = tuple(map(lambda ab: (ab[1][0] - ab[0][0], ab[1][1] - ab[0][1]), zip(cp, gp)))
    v_cp = _min_v_one_plus_i_poly(cp)
    v_diffp = _min_v_one_plus_i_poly(diff_p)

    # Complex alternating product Delta(g) / Delta(c) over all subsets S of prime_factors
    subsets = tuple(
        chain.from_iterable(
            map(lambda k: tuple(combinations(prime_factors, k)), range(len(prime_factors) + 1))
        )
    )

    def _eval_subset(sub: Tuple[int, ...]) -> complex:
        def _char_val(z3: int) -> complex:
            if not sub:
                return 1.0 + 0.0j
            ang = sum(map(lambda p: (2.0 * math.pi * float(z3 % p)) / float(p), sub))
            return cmath.rect(1.0, ang)

        c_s = sum(map(lambda pz: _char_val(pz[1]), pairs), 0.0j)
        g_s = sum(
            map(
                lambda pz: complex(*gi_lut[((pz[0] - 1) // 2) % 4]) * _char_val(pz[1]),
                pairs,
            ),
            0.0j,
        )
        if abs(c_s) < 1e-12:
            return 1.0 + 0.0j
        ratio = g_s / c_s
        return ratio if (len(sub) % 2 == 0) else (1.0 / ratio if abs(ratio) > 1e-12 else 1.0 + 0.0j)

    delta_ratio = reduce(lambda a, b: a * b, map(_eval_subset, subsets), 1.0 + 0.0j)
    gc_c = complex(g0[0], g0[1]) / complex(c0[0], c0[1]) if (c0[0] != 0 or c0[1] != 0) else 0.0j
    d_sum = sum(map(lambda pz: d_lut[((pz[0] - 1) // 2) % 4], pairs))
    return {
        "n_leaves": len(pairs),
        "q0": q0,
        "v_c0": v_c0,
        "v_diff0": v_diff0,
        "v_L0": v_L0,
        "v_cp": v_cp,
        "v_diffp": v_diffp,
        "d_over_c": round(float(d_sum) / float(len(pairs)), 4),
        "g_over_c_abs": round(abs(gc_c), 6),
        "g_over_c_im": round(gc_c.imag, 6),
        "delta_abs_err": round(abs(abs(delta_ratio) - 1.0), 6),
        "delta_phase": round(cmath.phase(delta_ratio), 6),
        "mod4_g_eq_neg_ic_ok": mod4_ok,
    }


def excised_pairs_pos(tree: ExactAdelicPrunedTree) -> Tuple[Tuple[int, int], ...]:
    k_exc = max(2, tree.horizon_l // 2)
    exc = filter(lambda n: not all(map(lambda b: b == 1, n.coord.word_bits[:k_exc])), tree.leaves)
    return tuple(map(lambda n: (n.coord.z_address, n.coord.x_state), exc))


def excised_pairs_neg_aper(tree: ExactAdelicPrunedTree) -> Tuple[Tuple[int, int], ...]:
    aper = filter(
        lambda n: n.coord.is_aperiodic and n.coord.z_address not in (1, 5, 17),
        tree.leaves,
    )
    return tuple(map(lambda n: (n.coord.z_address, n.coord.x_state), aper))


def random_mod4_pairs(count: int, horizon_l: int, seed: int) -> Tuple[Tuple[int, int], ...]:
    rng = random.Random(seed)
    mod_l = 1 << horizon_l
    if mod_l <= 4 or count <= 0:
        return ()
    pool = tuple(range(3, mod_l, 4))
    chosen_z = tuple(map(lambda _i: rng.choice(pool), range(count)))
    chosen_z3 = tuple(map(lambda _i: rng.randrange(1, max(2, mod_l), 2), range(count)))
    return tuple(zip(chosen_z, chosen_z3))


@dataclass(frozen=True)
class CyclotomicRatioReport:
    """Track E1 summary across `L` and odd factors `q_0`."""

    rows: Tuple[Dict[str, object], ...]
    exact_viols: int
    separates_pos_from_neg_and_null: bool

    def to_dict(self) -> Dict[str, object]:
        return {"rows": list(self.rows), "exact_viols": self.exact_viols, "separates_pos_from_neg_and_null": self.separates_pos_from_neg_and_null}


class CyclotomicTwoAdicRatioEngine:
    """Track E1: `openai/math` Family `179`-inspired `(1 + i)`-adic `C_4 x C_{q_0}` ratio audit."""

    @staticmethod
    def run(
        horizons: Sequence[int] = (6, 8, 10, 12, 14),
        q0_specs: Sequence[Tuple[int, Tuple[int, ...]]] = ((3, (3,)), (5, (5,)), (15, (3, 5)), (21, (3, 7))),
        seed: int = 42,
    ) -> CyclotomicRatioReport:
        def _eval_l(lv: int) -> Tuple[Tuple[Dict[str, object], ...], int]:
            pos_p = excised_pairs_pos(ExactAdelicPrunedTree.build(lv, 3, 1))
            neg_p = excised_pairs_neg_aper(ExactAdelicPrunedTree.build(lv, 3, -1))
            null_p = random_mod4_pairs(len(pos_p), lv, seed + lv * 17)

            def _eval_q(qspec: Tuple[int, Tuple[int, ...]]) -> Tuple[Dict[str, object], int]:
                q0, pfacs = qspec
                ps, ns, rs = c4_cq_ratio_stats(pos_p, q0, pfacs), c4_cq_ratio_stats(neg_p, q0, pfacs), c4_cq_ratio_stats(null_p, q0, pfacs)
                viol = 0 if (ps["mod4_g_eq_neg_ic_ok"] and ns["mod4_g_eq_neg_ic_ok"]) else 1
                row: Dict[str, object] = {
                    "L": lv, "q0": q0, "n_pos": ps["n_leaves"], "n_neg": ns["n_leaves"],
                    "pos_g_over_c_im": ps["g_over_c_im"], "neg_g_over_c_im": ns["g_over_c_im"], "null_g_over_c_im": rs["g_over_c_im"],
                    "pos_v_L0": ps["v_L0"], "neg_v_L0": ns["v_L0"], "null_v_L0": rs["v_L0"],
                    "pos_delta_abs_err": ps["delta_abs_err"], "neg_delta_abs_err": ns["delta_abs_err"], "null_delta_abs_err": rs["delta_abs_err"],
                    "pos_delta_phase": ps["delta_phase"], "null_delta_phase": rs["delta_phase"],
                }
                return (row, viol)

            q_out = tuple(map(_eval_q, q0_specs))
            return (tuple(map(lambda x: x[0], q_out)), sum(map(lambda x: x[1], q_out)))

        l_out = tuple(map(_eval_l, horizons))
        all_rows = tuple(chain.from_iterable(map(lambda x: x[0], l_out)))
        tot_viols = sum(map(lambda x: x[1], l_out))
        big_rows = tuple(filter(lambda r: int(r["L"]) >= 12 and int(r["q0"]) == 15, all_rows))
        sep = bool(big_rows and all(map(lambda r: abs(float(r["pos_delta_abs_err"])) > 0.10 and abs(float(r["pos_delta_abs_err"])) > 3.0 * max(0.01, float(r["null_delta_abs_err"])), big_rows)))
        return CyclotomicRatioReport(rows=all_rows, exact_viols=tot_viols, separates_pos_from_neg_and_null=sep)


def integrate_i2_piecewise(u_lo: float, u_hi: float, w_v: float, c_v: float, d_v: float) -> float:
    """Exact integral of `min(u * w_v, d_v, 2 * c_v - u * w_v) / u^2` on `[u_lo, u_hi]`."""
    if u_hi <= u_lo or w_v <= 0.0 or d_v <= 0.0 or c_v <= 0.0:
        return 0.0
    bps = tuple(
        sorted(
            set(
                filter(
                    lambda u: u_lo < u < u_hi,
                    (d_v / w_v, (2.0 * c_v - d_v) / w_v, (2.0 * c_v) / w_v),
                )
            )
        )
    )
    knots = (u_lo,) + bps + (u_hi,)

    def _seg(idx: int) -> float:
        a, b = knots[idx], knots[idx + 1]
        mid = 0.5 * (a + b)
        x = mid * w_v
        if x <= 0.0 or x >= 2.0 * c_v:
            return 0.0
        if x <= d_v:
            return w_v * math.log(b / a)
        if x <= 2.0 * c_v - d_v:
            return d_v * (1.0 / a - 1.0 / b)
        return 2.0 * c_v * (1.0 / a - 1.0 / b) - w_v * math.log(b / a)

    return sum(map(_seg, range(len(knots) - 1)))


def evaluate_385d_chain(
    a_val: int,
    c_val: int,
    x0: int,
    cap_l: int,
) -> Tuple[Dict[str, object], int]:
    """Evaluate `oai_385d` Theorem 2.1 + 3.1 functional on one ordered run-pair chain."""
    orb = ShortcutMap(a_val, c_val).orbit(x0, cap_l)
    eff_l = max(4, min(cap_l, orb.ballot_depth))
    pref_orb = ShortcutMap(a_val, c_val).orbit(x0, eff_l)
    chain_obj = RunPairChainExtractor.extract(pref_orb)
    k = chain_obj.num_pairs
    if k < 2:
        return (
            {
                "map": f"{a_val}x{c_val:+d}@{x0}",
                "k_pairs": k,
                "h_min": chain_obj.h_min,
                "lhs": 0.0,
                "rhs": 0.0,
                "lhs_over_rhs": 0.0,
                "balance_ok": False,
                "max_line_mass_frac": 1.0,
            },
            0,
        )

    def _pair_data(j: int) -> Tuple[int, float, float, float, float, float, Tuple[int, int]]:
        u_j = chain_obj.u_vals[j]
        r_j = chain_obj.r_vals[j]
        q_j = chain_obj.q_vals[j]
        t_nxt = chain_obj.odd_run_starts[j + 1]
        x_nxt = pref_orb.states[t_nxt]
        a_j = (3 ** u_j) * q_j
        b_j = (1 << r_j) * x_nxt
        viol = 0 if (a_j - b_j == c_val) else 1
        g = math.gcd(abs(a_j), abs(b_j))
        pa, pb = a_j // g, b_j // g
        h_j = math.log(float(max(1, abs(pa), abs(pb))))
        m3 = v3(a_j)
        c3 = float(m3) * math.log(3.0)
        d3 = (float(m3 - 1) if (m3 > 0 and m3 % 3 != 0) else float(m3)) * math.log(3.0)
        m2 = v2(b_j)
        c2 = float(m2) * math.log(2.0)
        d2 = (float(m2 - 1) if (m2 > 0 and m2 % 2 != 0) else float(m2)) * math.log(2.0)
        return (viol, h_j, c2, d2, c3, d3, (pa, pb))

    pdata = tuple(map(_pair_data, range(k)))
    viols = sum(map(lambda t: t[0], pdata))

    # Disjoint frequency intervals in reciprocal variable s_j = 1 / u_j inside [1, 2]
    ds = 1.0 / float(k)
    intervals = tuple(
        map(lambda j: (1.0 / (1.0 + float(j + 1) * ds), 1.0 / (1.0 + float(j) * ds)), range(k))
    )
    widths = tuple(map(lambda iv: 1.0 / iv[0] - 1.0 / iv[1], intervals))

    def _opt_place_gain(c_seq: Tuple[float, ...], d_seq: Tuple[float, ...]) -> Tuple[float, float]:
        cand_w = sorted(
            set(
                chain.from_iterable(
                    map(
                        lambda j: (
                            d_seq[j] / intervals[j][0],
                            d_seq[j] / intervals[j][1],
                            c_seq[j] / intervals[j][0],
                        ),
                        range(k),
                    )
                )
            )
        )
        valid_w = tuple(filter(lambda w: w > 0.0, cand_w))
        if not valid_w:
            return (0.0, 0.0)
        scored = tuple(
            map(
                lambda w: (
                    sum(
                        map(
                            lambda j: integrate_i2_piecewise(intervals[j][0], intervals[j][1], w, c_seq[j], d_seq[j]),
                            range(k),
                        )
                    ),
                    w,
                ),
                valid_w,
            )
        )
        best_g, best_w = max(scored, key=lambda gw: gw[0])
        return (best_g, best_w)

    g2, w2 = _opt_place_gain(
        tuple(map(lambda t: t[2], pdata)),
        tuple(map(lambda t: t[3], pdata)),
    )
    g3, w3 = _opt_place_gain(
        tuple(map(lambda t: t[4], pdata)),
        tuple(map(lambda t: t[5], pdata)),
    )

    # Target heights: alpha_2 = [1:0] (h=0), alpha_3 = [1:1] shifted by c (h=log|c|)
    h_alpha2 = 0.0
    h_alpha3 = math.log(float(max(1, abs(c_val))))
    pt_mass = sum(widths)
    tot_mass = pt_mass + w2 + w3
    max_line_frac = (max(w2, w3, max(widths)) / tot_mass) if tot_mass > 0.0 else 1.0
    balance_ok = max_line_frac <= 0.5 + 1e-12

    # Reciprocal-frequency kernels C_P and D_P across distinct intervals i < j
    mids = tuple(map(lambda iv: 0.5 * (1.0 / iv[0] + 1.0 / iv[1]), intervals))
    pts = tuple(map(lambda t: t[6], pdata))

    def _pair_kernel(ij: Tuple[int, int]) -> Tuple[float, float]:
        i, j = ij
        same = -1.0 if (pts[i] == pts[j]) else 1.0
        sep = max(1e-9, abs(mids[i] - mids[j]))
        add = mids[i] + mids[j]
        w_ij = widths[i] * widths[j]
        return (same * w_ij / sep, same * w_ij / add)

    pair_idxs = tuple(combinations(range(k), 2))
    ker_vals = tuple(map(_pair_kernel, pair_idxs))
    c_p = sum(map(lambda kv: kv[0], ker_vals))
    d_p = sum(map(lambda kv: kv[1], ker_vals))

    lhs = g2 + g3
    pt_height_int = sum(map(lambda j: widths[j] * pdata[j][1], range(k)))
    rhs = (w2 * h_alpha2) + (w3 * h_alpha3) + pt_height_int + 0.5 * (c_p + d_p)
    ratio = (lhs / rhs) if rhs > 1e-12 else 0.0
    return (
        {
            "map": f"{a_val}x{c_val:+d}@{x0}",
            "eff_l": eff_l,
            "k_pairs": k,
            "h_min": chain_obj.h_min,
            "g2": round(g2, 4),
            "g3": round(g3, 4),
            "w2": round(w2, 4),
            "w3": round(w3, 4),
            "lhs": round(lhs, 4),
            "pt_height_int": round(pt_height_int, 4),
            "kernel_half_cd": round(0.5 * (c_p + d_p), 4),
            "rhs": round(rhs, 4),
            "lhs_over_rhs": round(ratio, 6),
            "balance_ok": balance_ok,
            "max_line_mass_frac": round(max_line_frac, 4),
        },
        viols,
    )


@dataclass(frozen=True)
class SpectralHeightReport:
    """Track E2 summary comparing champions vs aperiodic foils under `oai_385d` Theorem 2.1."""

    champion_rows: Tuple[Dict[str, object], ...]
    foil_rows: Tuple[Dict[str, object], ...]
    exact_viols: int
    any_lhs_gt_rhs: bool

    def to_dict(self) -> Dict[str, object]:
        return {"champion_rows": list(self.champion_rows), "foil_rows": list(self.foil_rows), "exact_viols": self.exact_viols, "any_lhs_gt_rhs": self.any_lhs_gt_rhs}


class SpectralHeightIntervalEngine:
    """Track E2: `openai/math` Family `385d` Theorem 2.1 evaluator on Regime-B run-pair chains."""

    @staticmethod
    def run(cap_l: int = 160) -> SpectralHeightReport:
        c_res = tuple(map(lambda x0: evaluate_385d_chain(3, 1, x0, cap_l), E_CHAMPIONS))
        f_res = tuple(map(lambda spec: evaluate_385d_chain(spec[0], spec[1], spec[2], cap_l), E_APER_FOILS))
        c_rows, f_rows = tuple(map(lambda p: p[0], c_res)), tuple(map(lambda p: p[0], f_res))
        viols = sum(map(lambda p: p[1], c_res)) + sum(map(lambda p: p[1], f_res))
        return SpectralHeightReport(champion_rows=c_rows, foil_rows=f_rows, exact_viols=viols, any_lhs_gt_rhs=any(map(lambda r: float(r["lhs_over_rhs"]) > 1.0, c_rows + f_rows)))


def _gauss_jordan_inv_fraction(mat: Sequence[Sequence[int]]) -> Tuple[Tuple[Fraction, ...], ...]:
    """Exact rational matrix inverse via loop-free functional Gauss-Jordan elimination."""
    n = len(mat)
    aug_init = tuple(
        map(
            lambda i: tuple(map(Fraction, mat[i]))
            + tuple(map(lambda j: Fraction(1 if j == i else 0), range(n))),
            range(n),
        )
    )

    def _elim_col(
        rows: Tuple[Tuple[Fraction, ...], ...],
        col: int,
    ) -> Tuple[Tuple[Fraction, ...], ...]:
        piv_i = next(filter(lambda r: r >= col and rows[r][col] != 0, range(n)), None)
        if piv_i is None:
            raise ValueError("Singular lattice basis")
        swapped = (
            rows[:col] + (rows[piv_i],) + rows[col + 1 : piv_i] + (rows[col],) + rows[piv_i + 1 :]
            if piv_i != col
            else rows
        )
        piv_val = swapped[col][col]
        piv_row = tuple(map(lambda v: v / piv_val, swapped[col]))

        def _upd_row(r: int) -> Tuple[Fraction, ...]:
            if r == col:
                return piv_row
            fac = swapped[r][col]
            if fac == 0:
                return swapped[r]
            return tuple(map(lambda xy: xy[0] - fac * xy[1], zip(swapped[r], piv_row)))

        return tuple(map(_upd_row, range(n)))

    reduced = reduce(_elim_col, range(n), aug_init)
    return tuple(map(lambda row: row[n:], reduced))


def _dot_frac_float(v_a: Sequence[Fraction], v_b: Sequence[float]) -> float:
    return sum(map(lambda ab: float(ab[0]) * ab[1], zip(v_a, v_b)))


def multi_cut_dual_gaussian(
    a_val: int,
    c_val: int,
    x0: int,
    horizon_l: int,
    m_cuts: int,
) -> Tuple[Dict[str, object], int]:
    """Build `(m+2)`-dim multi-cut shift lattice, invert dual basis, evaluate `cos`/`sin` mass."""
    orb = ShortcutMap(a_val, c_val).orbit(x0, horizon_l)
    eff_l = min(horizon_l, orb.ballot_depth)
    if eff_l < (m_cuts + 2):
        return (
            {
                "map": f"{a_val}x{c_val:+d}@{x0}",
                "m_cuts": m_cuts,
                "eff_l": eff_l,
                "cos_pos": 0.0,
                "cos_neg": 0.0,
                "sin_pos": 0.0,
                "sin_neg": 0.0,
                "min_dual_norm": 0.0,
            },
            0,
        )
    cuts = tuple(map(lambda j: max(1, (j * eff_l) // (m_cuts + 1)), range(1, m_cuts + 1)))
    bits = tuple(map(orb.word.bit, range(eff_l)))
    mods = tuple(map(lambda t: 1 << t, cuts))
    m_ones = tuple(map(lambda t: sum(bits[:t]), cuts))
    w_cs = tuple(map(lambda t: word_c_from_bits(bits[:t], a_val=a_val), cuts))
    w_scale = 1 << max(1, eff_l // 2)
    dim = m_cuts + 2

    # Construct lower-triangular (m+2) x (m+2) basis rows:
    # rows 0..m-1: mod 2^{t_j} basis vectors
    # row m:       (a^{m_{t_j}}, ..., 1, 0)
    # row m+1:     (c * wc_j, ..., 0, w_scale)
    def _mk_row(i: int) -> Tuple[int, ...]:
        if i < m_cuts:
            return tuple(map(lambda j: mods[i] if j == i else 0, range(dim)))
        if i == m_cuts:
            return tuple(map(lambda j: pow(a_val, m_ones[j], mods[j]), range(m_cuts))) + (1, 0)
        return tuple(map(lambda j: (c_val * w_cs[j]) % mods[j], range(m_cuts))) + (0, w_scale)

    basis = tuple(map(_mk_row, range(dim)))
    red_basis = lll_reduce(basis)
    inv_b = _gauss_jordan_inv_fraction(red_basis)
    # Dual basis B* = (B^{-1})^T => rows of B* are columns of inv_b
    dual_rows = tuple(map(lambda col: tuple(map(lambda row: row[col], inv_b)), range(dim)))

    # Verify B * (B*)^T == I exactly
    def _check_id(i: int) -> int:
        return sum(
            map(
                lambda j: 0
                if (
                    sum(map(lambda k: Fraction(red_basis[i][k]) * dual_rows[j][k], range(dim)))
                    == (Fraction(1) if i == j else Fraction(0))
                )
                else 1,
                range(dim),
            )
        )

    viols = sum(map(_check_id, range(dim)))
    norms = tuple(map(lambda y: math.sqrt(sum(map(lambda v: float(v) * float(v), y))), dual_rows))
    min_dual_norm = min(norms)
    tau = (1.0 / min_dual_norm) if min_dual_norm > 1e-15 else 1.0

    # Target shift t_+ (actual +c shift) vs t_- (reflected -c shift)
    t_pos = tuple(map(lambda j: float((c_val * w_cs[j]) % mods[j]) / float(mods[j]), range(m_cuts))) + (0.0, 0.0)
    t_neg = tuple(map(lambda v: -v, t_pos))

    def _gauss_trig(t_vec: Tuple[float, ...]) -> Tuple[float, float]:
        weights = tuple(map(lambda n: math.exp(-math.pi * (tau * n) ** 2), norms))
        phases = tuple(map(lambda y: 2.0 * math.pi * _dot_frac_float(y, t_vec), dual_rows))
        c_sum = sum(map(lambda wp: wp[0] * math.cos(wp[1]), zip(weights, phases)))
        s_sum = sum(map(lambda wp: wp[0] * math.sin(wp[1]), zip(weights, phases)))
        return (c_sum, s_sum)

    cos_p, sin_p = _gauss_trig(t_pos)
    cos_n, sin_n = _gauss_trig(t_neg)
    return (
        {
            "map": f"{a_val}x{c_val:+d}@{x0}",
            "m_cuts": m_cuts,
            "eff_l": eff_l,
            "min_dual_norm": round(min_dual_norm, 6),
            "cos_pos": round(cos_p, 6),
            "cos_neg": round(cos_n, 6),
            "sin_pos": round(sin_p, 6),
            "sin_neg": round(sin_n, 6),
            "cos_sym_err": round(abs(cos_p - cos_n), 12),
        },
        viols,
    )


def rescaled_l3_capacity(dag: StratifiedBallotDAG, lam: float) -> Tuple[float, float, float]:
    """Compute exact rescaled `oai_229b` `L^3` capacity `(S_root, cap_3_lam, bd_frac)` on `dag`."""
    eff_l = dag.horizon_l
    inv_lam4 = lam ** (-4.0)
    last_states = dag.layers[eff_l].prefix_dict()
    s_end = dict(map(lambda st: (st, 0.0), last_states.keys()))
    m_mins = tuple(map(lambda ly: ly.m_min, dag.layers))

    def _bwd(acc: Dict[Tuple[int, int, int], float], t_v: int) -> Dict[Tuple[int, int, int], float]:
        nxt = acc
        m_lo = m_mins[t_v + 1]
        cur_keys = dag.layers[t_v].prefix_dict().keys()
        is_last_edge = (t_v == eff_l - 1)

        def _val(st: Tuple[int, int, int]) -> Tuple[Tuple[int, int, int], float]:
            m_v, z_run, k00 = st
            ch = ()
            if m_v >= m_lo:
                nxt_z = (z_run + 1) if dag.max_zero_run_len is not None else 1
                if dag.max_zero_run_len is None or nxt_z <= dag.max_zero_run_len:
                    add_00 = 1 if z_run >= 1 else 0
                    nxt_00 = (k00 + add_00) if (dag.max_00_count is not None or eff_l <= 60) else 0
                    st0 = (m_v, nxt_z, nxt_00)
                    if st0 in nxt:
                        ch = ch + (st0,)
            st1 = (m_v + 1, 0, k00)
            if (m_v + 1) >= m_lo and st1 in nxt:
                ch = ch + (st1,)
            if not ch:
                return (st, float("inf"))
            if is_last_edge:
                return (st, 1.0)
            cond = sum(map(lambda sc: (1.0 / math.sqrt(nxt[sc])) if nxt[sc] > 0.0 and math.isfinite(nxt[sc]) else 0.0, ch))
            if cond <= 1e-300:
                return (st, float("inf"))
            s_val = 1.0 + inv_lam4 / (cond * cond)
            return (st, s_val)

        return dict(map(_val, cur_keys))

    s_root_map = reduce(_bwd, range(eff_l - 1, -1, -1), s_end)
    s_root = s_root_map.get((0, 0, 0), float("inf"))
    cap = (lam * lam / math.sqrt(s_root)) if (s_root > 0.0 and math.isfinite(s_root)) else 0.0
    return (s_root, cap, dag.boundary_slice_fraction())


@dataclass(frozen=True)
class DualLatticeCapacityReport:
    """Track E3 summary covering E3a dual-lattice Gaussian mass & E3b `L^3` tree capacity."""

    e3a_rows: Tuple[Dict[str, object], ...]
    e3b_rows: Tuple[Dict[str, object], ...]
    rho_star: float
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {"e3a_rows": list(self.e3a_rows), "e3b_rows": list(self.e3b_rows), "rho_star": round(self.rho_star, 10), "exact_viols": self.exact_viols}


class DualLatticeAndTreeCapacityEngine:
    """Track E3: `lattices/` P3 dual-lattice Gaussian mass & `openai/math` `229b` `L^3` capacity."""

    @staticmethod
    def run(
        e3a_horizons: Sequence[int] = (24, 36, 48),
        m_cuts_list: Sequence[int] = (3, 4, 5),
        e3b_horizons: Sequence[int] = (40, 80, 120),
        lam: float = 0.78,
    ) -> DualLatticeCapacityReport:
        specs = ((3, 1, 27), (3, 1, 703), (3, 1, 35655), (3, -1, 11025), (3, -23, 4351))
        grid_a = tuple(chain.from_iterable(map(lambda sp: tuple(chain.from_iterable(map(lambda lv: tuple(map(lambda mc: (sp, lv, mc), m_cuts_list)), e3a_horizons))), specs)))
        res_a = tuple(map(lambda it: multi_cut_dual_gaussian(it[0][0], it[0][1], it[0][2], it[1], it[2]), grid_a))
        rows_a, viols_a = tuple(map(lambda p: p[0], res_a)), sum(map(lambda p: p[1], res_a))
        rho_star = TransferMatrixResolvent.analyse_trivariate_k00().critical_k00_density_rho_star

        def _cap_specs_for_l(lv: int) -> Tuple[Tuple[str, int, int | None], ...]:
            return (
                ("k00=0", lv, 0), ("k00=1", lv, 1), ("k00=2", lv, 2),
                ("k00=logL", lv, max(1, int(math.log(float(lv))))),
                ("k00=0.05L", lv, int(math.floor(0.05 * float(lv)))),
                ("k00=rho*L", lv, int(math.floor(rho_star * float(lv)))),
                ("k00=0.14L", lv, int(math.floor(0.14 * float(lv)))),
                ("full_CL", lv, None),
            )

        grid_b = tuple(chain.from_iterable(map(_cap_specs_for_l, e3b_horizons)))

        def _eval_cap(item: Tuple[str, int, int | None]) -> Dict[str, object]:
            label, lv, cap_k = item
            s_root, cap_v, bd_frac = rescaled_l3_capacity(StratifiedBallotDAG.build(lv, 3, 1, max_00_count=cap_k), lam)
            return {"regime": label, "L": lv, "max_00": cap_k, "lambda": lam, "S_root": round(s_root, 4) if math.isfinite(s_root) else "inf", "cap_3_lam": round(cap_v, 6), "bd_frac": round(bd_frac, 6)}

        return DualLatticeCapacityReport(e3a_rows=rows_a, e3b_rows=tuple(map(_eval_cap, grid_b)), rho_star=rho_star, exact_viols=viols_a)


__all__ = [
    "CyclotomicRatioReport",
    "CyclotomicTwoAdicRatioEngine",
    "DualLatticeAndTreeCapacityEngine",
    "DualLatticeCapacityReport",
    "E_APER_FOILS",
    "E_CHAMPIONS",
    "SpectralHeightIntervalEngine",
    "SpectralHeightReport",
    "c4_cq_ratio_stats",
    "evaluate_385d_chain",
    "excised_pairs_neg_aper",
    "excised_pairs_pos",
    "integrate_i2_piecewise",
    "multi_cut_dual_gaussian",
    "random_mod4_pairs",
    "rescaled_l3_capacity",
    "v_one_plus_i",
]

# APAF Bioinformatics | external_mines_engines.py | Approved | 2026-12-21
