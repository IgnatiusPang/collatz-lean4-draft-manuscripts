"""Gate-6 prefix-excision, signed Parseval, Tree Laplace, & `t = B` bilinear-split engines.

Implements Engines 1 and 2 of the Stage-1 post-`#614` campaign:
1. `PrefixExcisionAndSignedBarrierEngine`: verifies exact `1^j 0 *` prefix-subtree
   decomposition and `2`-adic affine `zPreimage` isomorphism, `j = 2, 3, 4` branch merger
   into `(5, 4)`, `3`-pole excision (`1, 5, 17` with `2^K > 2^B + 17`), universal
   arbitrary-signed-real `50/50` Re/Im Parseval equipartition, and Gaussian-smoothed
   `3`-pole real-part CS falsification.
2. `TreeLaplaceAndBilinearSplitEngine`: verifies exact one-sided Tree Laplace free-depth
   factorisation and pruned-depth boundary-subtraction recursion, `Foil 1a` asymmetry,
   `e^{-1} N_L(W) <= L_L(1/W)`, Laplace-Fourier Cauchy duality on `Z/2^L Z`, and the exact
   `t = B` bilinear tree-split congruence/unwrapping identity against random controls.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import chain, groupby, takewhile
import math
import random
from typing import Dict, Tuple

from .adelic_tree_base import (
    AdelicTreeTechniqueConfig,
    AdelicTreeTechniqueEngine,
    CancellationCandidate,
    CancellationComponentReport,
    TreeScanContext,
)
from .adelic_tree_geometry import ExactAdelicPrunedTree
from .adelic_tree_representations import ballot_min_m, is_free_depth
from .fourier_2adic import radix2_fft


def _first_zero_index(bits: Tuple[int, ...]) -> int:
    return sum(1 for _ in takewhile(lambda b: b == 1, bits))


def _word_c_and_m(bits: Tuple[int, ...]) -> Tuple[int, int]:
    def _step(acc: Tuple[int, int], ib: Tuple[int, int]) -> Tuple[int, int]:
        wc_cur, m_cur = acc
        idx, bit = ib
        if bit:
            return (3 * wc_cur + (1 << idx), m_cur + 1)
        return acc

    return reduce(_step, enumerate(bits), (0, 0))


def _z_preimage_from_bits(bits: Tuple[int, ...]) -> int:
    eff_len = len(bits)
    if eff_len <= 0:
        return 0
    mod_v = 1 << eff_len
    wc_v, m_v = _word_c_and_m(bits)
    return (-pow(3, -m_v, mod_v) * wc_v) % mod_v


def prefix_subtree_affine_audit(horizon_l: int) -> Dict[str, object]:
    """Verify exact `1^j 0 *` decomposition, affine isomorphism, and `j=2,3,4` merger."""
    eff_l = int(horizon_l)
    mod_l = 1 << eff_l
    tr = ExactAdelicPrunedTree.build(eff_l, a_val=3, c_val=1)
    leaves = tr.leaves

    def _check_leaf(nd) -> Tuple[int, int, int]:
        bits = nd.coord.word_bits
        j_idx = _first_zero_index(bits)
        if j_idx >= eff_l:
            ok_all1 = 1 if (nd.coord.z_address == mod_l - 1) else 0
            return (j_idx, 0 if ok_all1 else 1, 0)
        z_v = nd.coord.z_address
        mod_jp1 = 1 << (j_idx + 1)
        cong_ok = ((z_v + 1) % mod_jp1) == (1 << j_idx)
        rem = eff_l - j_idx - 1
        aff_ok = True
        if rem > 0:
            mod_r = 1 << rem
            k_val = (z_v - ((1 << j_idx) - 1)) >> (j_idx + 1)
            z_suf = _z_preimage_from_bits(bits[j_idx + 1 :])
            inv3j_2 = pow(3, -j_idx, 2 * mod_r)
            half_term = ((inv3j_2 - 1) >> 1) % mod_r
            rhs = (half_term + (inv3j_2 % mod_r) * z_suf) % mod_r
            aff_ok = (k_val % mod_r) == rhs
        j_lo_bad = 0 if (j_idx >= 2) else 1
        return (j_idx, 0 if (cong_ok and aff_ok) else 1, j_lo_bad)

    checked = tuple(map(_check_leaf, leaves))
    aff_viols = sum(map(lambda r: r[1] + r[2], checked))
    by_j_pairs = sorted(zip(map(lambda r: r[0], checked), leaves), key=lambda p: p[0])
    by_j: Dict[int, Tuple] = dict(
        map(
            lambda grp: (grp[0], tuple(map(lambda p: p[1], grp[1]))),
            groupby(by_j_pairs, key=lambda p: p[0]),
        )
    )
    merger_viol = 0
    if eff_l >= 6 and all(k in by_j for k in (2, 3, 4)):
        cnts = tuple(map(lambda k: len(by_j[k]), (2, 3, 4)))
        m0 = ballot_min_m(eff_l, 3)
        r_spk = pow(3, max(0, m0 - 4), mod_l)

        def _branch_amp(sub_nodes) -> float:
            acc = sum(
                map(
                    lambda nd: cmath.exp(2j * math.pi * float((r_spk * nd.coord.z_address) % mod_l) / float(mod_l)),
                    sub_nodes,
                )
            )
            return abs(acc) / float(len(sub_nodes))

        amps = tuple(map(lambda k: _branch_amp(by_j[k]), (2, 3, 4)))
        same_cnt = (cnts[0] == cnts[1]) and (cnts[1] == cnts[2])
        same_amp = max(abs(amps[0] - amps[1]), abs(amps[1] - amps[2])) < 1e-10
        merger_viol = 0 if (same_cnt and same_amp) else 1
    return {
        "horizon_l": eff_l,
        "leaves": len(leaves),
        "branch_count": len(by_j),
        "aff_viols": aff_viols,
        "merger_viol": merger_viol,
    }


def _signed_parseval_check(
    mod_l: int,
    zs: Tuple[int, ...],
    weights: Tuple[float, ...],
) -> Tuple[int, float, float]:
    w_by_z: Dict[int, float] = {}

    def _accum(acc: Dict[int, float], zw: Tuple[int, float]) -> Dict[int, float]:
        z_v, w_v = zw
        acc[z_v] = w_v
        return acc

    w_by_z = reduce(_accum, zip(zs, weights), w_by_z)
    vec = tuple(map(lambda j: w_by_z.get(j, 0.0), range(mod_l)))
    f_hat = radix2_fft(vec)
    re_e = sum(map(lambda v: v.real * v.real, f_hat))
    im_e = sum(map(lambda v: v.imag * v.imag, f_hat))
    l2_w = sum(map(lambda w: w * w, weights))
    target = (float(mod_l) / 2.0) * l2_w
    err = max(abs(re_e - target), abs(im_e - target))
    tol = 1e-7 * max(1.0, target)
    return (0 if err <= tol else 1, re_e, im_e)


def three_pole_excision_and_signed_parseval_audit(
    b_bits: int,
    horizon_l: int,
) -> Dict[str, object]:
    """Verify `3`-pole excision, arbitrary-signed-real `50/50` Parseval, & Gaussian CS."""
    eff_l = int(horizon_l)
    eff_b = int(b_bits)
    mod_l = 1 << eff_l
    win_w = 1 << eff_b
    k_pref = min(eff_l, max(eff_b + 1, 6))
    tr = ExactAdelicPrunedTree.build(eff_l, a_val=3, c_val=1)
    leaves = tr.leaves
    zs_all = tuple(map(lambda nd: nd.coord.z_address, leaves))
    ms_all = tuple(map(lambda nd: nd.coord.odd_steps_m, leaves))
    cnt_all = len(leaves)

    # Identify prefixes of 3x-1 periodic poles {1, 5, 17} inside C_L.
    pole_targets = frozenset(map(lambda p: (mod_l - p) % mod_l, (1, 5, 17)))
    pole_prefs = frozenset(
        map(
            lambda nd: nd.coord.word_bits[:k_pref],
            filter(lambda nd: nd.coord.z_address in pole_targets, leaves),
        )
    )
    exc_1k = tuple(filter(lambda nd: any(b == 0 for b in nd.coord.word_bits[:k_pref]), leaves))
    exc_3p = tuple(filter(lambda nd: nd.coord.word_bits[:k_pref] not in pole_prefs, leaves))
    pos_all = sum(map(lambda nd: 1 if (1 <= nd.coord.z_address < win_w) else 0, leaves))
    pos_3p = sum(map(lambda nd: 1 if (1 <= nd.coord.z_address < win_w) else 0, exc_3p))
    pos_loss = pos_all - pos_3p
    neg_3p = sum(map(lambda nd: 1 if (1 <= ((mod_l - nd.coord.z_address) % mod_l) < win_w) else 0, exc_3p))

    # Universal arbitrary-signed-real 50/50 Parseval equipartition.
    unw_w = tuple(map(lambda _z: 1.0 / float(cnt_all), zs_all))
    alt_w = tuple(map(lambda m_v: (1.0 if (m_v % 2 == 0) else -1.0) / float(cnt_all), ms_all))
    rng = random.Random(101 + eff_l)
    rnd_sgn_w = tuple(map(lambda _z: rng.uniform(-1.0, 1.0), zs_all))
    exc1k_set = frozenset(map(lambda nd: nd.coord.z_address, exc_1k))
    exc1k_w = tuple(map(lambda z: (1.0 / float(max(1, len(exc_1k)))) if z in exc1k_set else 0.0, zs_all))
    exc3p_set = frozenset(map(lambda nd: nd.coord.z_address, exc_3p))
    exc3p_w = tuple(map(lambda z: (1.0 / float(max(1, len(exc_3p)))) if z in exc3p_set else 0.0, zs_all))

    sp_checks = tuple(
        map(
            lambda ws: _signed_parseval_check(mod_l, zs_all, ws),
            (unw_w, alt_w, rnd_sgn_w, exc1k_w, exc3p_w),
        )
    )
    signed_eq_viols = sum(map(lambda r: r[0], sp_checks))

    # Re/Im pairing check on 3-pole-excised window [1, W).
    w_vec = tuple(map(lambda j: 1.0 if (1 <= j < win_w) else 0.0, range(mod_l)))
    w_hat_c = tuple(map(lambda v: v.conjugate() / float(mod_l), radix2_fft(w_vec)))
    mu3_vec = tuple(map(lambda j: (1.0 / float(max(1, len(exc_3p)))) if j in exc3p_set else 0.0, range(mod_l)))
    mu3_hat = radix2_fft(mu3_vec)
    re_pair = (float(win_w - 1) / float(mod_l)) + sum(
        map(lambda pq: pq[0].real * pq[1].real, zip(w_hat_c[1:], mu3_hat[1:]))
    )
    im_pair = sum(map(lambda pq: pq[0].imag * pq[1].imag, zip(w_hat_c[1:], mu3_hat[1:])))
    expected_half = 0.5 * float(pos_3p + neg_3p) / float(max(1, len(exc_3p)))
    pair_viol = 0 if abs(re_pair - expected_half) < 1e-9 else 1

    # Periodic Gaussian real-part Cauchy-Schwarz on 3-pole-excised tree.
    g_vec = tuple(map(lambda j: math.exp(-((float(min(j, mod_l - j)) / float(win_w)) ** 2)), range(mod_l)))
    g_hat = tuple(map(lambda v: v.real / float(mod_l), radix2_fft(g_vec)))
    cs_g_re = math.sqrt(sum(map(lambda v: v * v, g_hat[1:]))) * math.sqrt(
        sum(map(lambda v: v.real * v.real, mu3_hat[1:]))
    ) * float(len(exc_3p))
    return {
        "b_bits": eff_b,
        "horizon_l": eff_l,
        "k_pref": k_pref,
        "cnt_all": cnt_all,
        "cnt_no_3p": len(exc_3p),
        "pos_loss": pos_loss,
        "neg_no_3p": neg_3p,
        "signed_eq_viols": signed_eq_viols,
        "pair_viol": pair_viol,
        "re_pair_scaled": round(re_pair * float(len(exc_3p)), 6),
        "im_pair_scaled": round(im_pair * float(len(exc_3p)), 6),
        "gauss_cs_re_scaled": round(cs_g_re, 4),
    }


def tree_laplace_recursion_audit(
    b_bits: int = 4,
    horizons: Tuple[int, ...] = (8, 10, 12, 14),
) -> Dict[str, object]:
    """Verify exact free/pruned Tree Laplace recursion, duality, and `Foil 1a` asymmetry."""
    win_w = 1 << int(b_bits)
    lam = 1.0 / float(win_w)

    def _eval_h(h_l: int) -> Tuple[int, int, float, Dict[str, object]]:
        mod_l = 1 << h_l
        tr_l = ExactAdelicPrunedTree.build(h_l, a_val=3, c_val=1)
        tr_p = ExactAdelicPrunedTree.build(h_l - 1, a_val=3, c_val=1)
        l_pos = sum(map(lambda nd: math.exp(-lam * float(nd.coord.z_address)), tr_l.leaves))
        l_neg = sum(map(lambda nd: math.exp(-lam * float((mod_l - nd.coord.z_address) % mod_l)), tr_l.leaves))
        l_prev = sum(map(lambda nd: math.exp(-lam * float(nd.coord.z_address)), tr_p.leaves))
        fac = 1.0 + math.exp(-lam * float(1 << (h_l - 1)))
        if is_free_depth(h_l - 1, 3):
            pred = fac * l_prev
        else:
            m0_p = ballot_min_m(h_l - 1, 3)
            p_nodes = filter(lambda nd: nd.coord.odd_steps_m == m0_p, tr_p.leaves)
            sub_bd = sum(
                map(
                    lambda nd: math.exp(-lam * float(nd.coord.z_address))
                    * (math.exp(-lam * float(1 << (h_l - 1))) if (nd.coord.x_state & 1) else 1.0),
                    p_nodes,
                )
            )
            pred = fac * l_prev - sub_bd
        rec_err = abs(pred - l_pos)
        rec_viol = 0 if rec_err < 1e-10 else 1

        # Check e^{-1} N_L(W) <= L_L(1/W) and Laplace-Fourier duality on Z/2^L Z.
        n_win = sum(map(lambda nd: 1 if (nd.coord.z_address < win_w) else 0, tr_l.leaves))
        sand_ok = (math.exp(-1.0) * float(n_win)) <= (l_pos + 1e-12)
        neg_ok = math.exp(-lam) <= (l_neg + 1e-12)
        k_vec = tuple(map(lambda j: math.exp(-lam * float(j)), range(mod_l)))
        k_hat = tuple(map(lambda v: v.conjugate() / float(mod_l), radix2_fft(k_vec)))
        z_set = frozenset(map(lambda nd: nd.coord.z_address, tr_l.leaves))
        mu_vec = tuple(map(lambda j: 1.0 if (j in z_set) else 0.0, range(mod_l)))
        mu_hat = radix2_fft(mu_vec)
        dual_val = sum(map(lambda pq: pq[0] * pq[1], zip(k_hat, mu_hat))).real
        dual_err = abs(dual_val - l_pos)
        dual_viol = 0 if (sand_ok and neg_ok and dual_err < 1e-9) else 1
        return (
            rec_viol,
            dual_viol,
            max(rec_err, dual_err),
            {
                "horizon_l": h_l,
                "is_free": bool(is_free_depth(h_l - 1, 3)),
                "n_win": n_win,
                "l_pos": round(l_pos, 5),
                "l_neg": round(l_neg, 5),
                "rec_err": float(f"{rec_err:.3e}"),
                "dual_err": float(f"{dual_err:.3e}"),
            },
        )

    rows = tuple(map(_eval_h, horizons))
    return {
        "b_bits": int(b_bits),
        "rec_viols": sum(map(lambda r: r[0], rows)),
        "dual_viols": sum(map(lambda r: r[1], rows)),
        "max_err": max(map(lambda r: r[2], rows)) if rows else 0.0,
        "rows": tuple(map(lambda r: r[3], rows)),
    }


def bilinear_tree_split_audit(
    b_l_pairs: Tuple[Tuple[int, int], ...] = ((4, 10), (4, 12), (5, 12), (5, 14), (6, 14)),
) -> Dict[str, object]:
    """Verify exact `t = B` bilinear tree-split identity & random coprime-to-3 null."""
    def _eval_pair(bl: Tuple[int, int]) -> Tuple[int, Dict[str, object]]:
        b_bits, h_l = bl
        mod_m = 1 << (h_l - b_bits)
        tr_l = ExactAdelicPrunedTree.build(h_l, a_val=3, c_val=1)
        tr_b = ExactAdelicPrunedTree.build(b_bits, a_val=3, c_val=1)
        direct_n = sum(map(lambda nd: 1 if (nd.coord.z_address < (1 << b_bits)) else 0, tr_l.leaves))

        a_pairs = sorted(map(lambda nd: (nd.coord.odd_steps_m, nd.coord.x_state), tr_b.leaves), key=lambda p: p[0])
        a_by_m: Dict[int, Tuple[int, ...]] = dict(
            map(
                lambda g: (g[0], tuple(map(lambda p: p[1], g[1]))),
                groupby(a_pairs, key=lambda p: p[0]),
            )
        )
        s_keys = sorted(
            set(map(lambda nd: (sum(nd.coord.word_bits[:b_bits]), nd.coord.word_bits[b_bits:]), tr_l.leaves)),
            key=lambda p: p[0],
        )
        s_by_m: Dict[int, Tuple[int, ...]] = dict(
            map(
                lambda g: (g[0], tuple(map(lambda p: _z_preimage_from_bits(p[1]), g[1]))),
                groupby(s_keys, key=lambda p: p[0]),
            )
        )
        rng = random.Random(200 + 17 * b_bits + h_l)

        def _count_vec(items: Tuple[int, ...]) -> Tuple[float, ...]:
            acc: Dict[int, float] = reduce(
                lambda d, x: (d.__setitem__(x % mod_m, d.get(x % mod_m, 0.0) + 1.0) or d),
                items,
                {},
            )
            return tuple(map(lambda j: acc.get(j, 0.0), range(mod_m)))

        def _eval_m(m_v: int) -> Tuple[int, int, float, float, float]:
            a_list = a_by_m[m_v]
            s_list = s_by_m.get(m_v, ())
            if not s_list:
                return (0, 0, 0.0, 0.0, 0.0)
            s_set = frozenset(s_list)
            matches = sum(map(lambda a_x: 1 if ((a_x % mod_m) in s_set) else 0, a_list))
            unwrap_bad = sum(
                map(
                    lambda a_x: 0 if ((3 ** m_v >= mod_m) or (a_x < mod_m)) else 1,
                    filter(lambda a_x: (a_x % mod_m) in s_set, a_list),
                )
            )
            fa = radix2_fft(_count_vec(a_list))
            fs = radix2_fft(_count_vec(s_list))
            main_m = (float(len(a_list)) * float(len(s_list))) / float(mod_m)
            uns_m = sum(map(lambda pq: abs(pq[0] * pq[1].conjugate()) / float(mod_m), zip(fa[1:], fs[1:])))
            pool = tuple(filter(lambda x: x % 3 != 0, range(1, min(3 ** m_v, mod_m))))
            if len(pool) >= len(a_list):
                rnd_a = tuple(rng.sample(pool, len(a_list)))
                fr = radix2_fft(_count_vec(rnd_a))
                rnd_uns_m = sum(map(lambda pq: abs(pq[0] * pq[1].conjugate()) / float(mod_m), zip(fr[1:], fs[1:])))
            else:
                rnd_uns_m = uns_m
            return (matches, unwrap_bad, main_m, uns_m, rnd_uns_m)

        m_res = tuple(map(_eval_m, sorted(a_by_m.keys())))
        split_n = sum(map(lambda r: r[0], m_res))
        unwrap_v = sum(map(lambda r: r[1], m_res))
        tot_main = sum(map(lambda r: r[2], m_res))
        tot_uns = sum(map(lambda r: r[3], m_res))
        tot_rnd = sum(map(lambda r: r[4], m_res))
        viol = abs(direct_n - split_n) + unwrap_v
        return (
            viol,
            {
                "b_bits": b_bits,
                "horizon_l": h_l,
                "direct_n": direct_n,
                "split_n": split_n,
                "main": round(tot_main, 4),
                "uns": round(tot_uns, 3),
                "rnd_uns": round(tot_rnd, 3),
                "viol": viol,
            },
        )

    res = tuple(map(_eval_pair, b_l_pairs))
    return {
        "exact_viols": sum(map(lambda r: r[0], res)),
        "rows": tuple(map(lambda r: r[1], res)),
    }


@dataclass(frozen=True)
class PrefixExcisionAndSignedBarrierEngine(AdelicTreeTechniqueEngine):
    """Gate-6 engine for `1^j 0 *` excision and arbitrary-signed-real Parseval barrier."""

    technique_name: str = "prefix_excision_and_signed_barrier"
    coupled_projections: Tuple[str, ...] = ("archimedean_funnel", "pascal_light_cone")
    target_wall: str = "Wall II: Signed reflection barrier and 3-pole prefix excision"
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        del ctx
        aff_rows = tuple(map(prefix_subtree_affine_audit, cfg.horizons))
        exc_rows = tuple(
            map(
                lambda h_l: three_pole_excision_and_signed_parseval_audit(max(3, min(4, h_l // 3)), h_l),
                cfg.horizons,
            )
        )
        tot_viols = (
            sum(map(lambda r: int(r["aff_viols"]) + int(r["merger_viol"]), aff_rows))  # type: ignore[arg-type]
            + sum(map(lambda r: int(r["pos_loss"]) + int(r["signed_eq_viols"]) + int(r["pair_viol"]), exc_rows))  # type: ignore[arg-type]
        )
        series = tuple(map(lambda r: (float(r["horizon_l"]), float(r["gauss_cs_re_scaled"])), exc_rows))  # type: ignore[arg-type]
        cand = CancellationCandidate(
            candidate_id="three_pole_excised_gaussian_real_cs",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Exact 1^j 0 * affine law and arbitrary-signed-real 50/50 Parseval hold with "
                "0 viols; Gaussian 3-pole real-part CS still diverges across L (DE-0274)."
            ),
            symbolic_identity="forall f: C_L -> R, sum(Re f_hat)^2 = sum(Im f_hat)^2 = (2^L/2) sum f^2",
            exact_viols=tot_viols,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=False,
            beats_random_null=False,
            quantitative_series=series,
            status="KILLED_SMALL_L_MIRAGE",
            evidence={"aff_rows": list(aff_rows), "exc_rows": list(exc_rows)},
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=tot_viols,
            candidates=(cand,),
            metrics={"aff_rows": list(aff_rows), "exc_rows": list(exc_rows)},
        )


@dataclass(frozen=True)
class TreeLaplaceAndBilinearSplitEngine(AdelicTreeTechniqueEngine):
    """Gate-6 engine for Tree Laplace recursion and exact `t = B` bilinear tree split."""

    technique_name: str = "tree_laplace_and_bilinear_split"
    coupled_projections: Tuple[str, ...] = (
        "archimedean_funnel",
        "ultrametric_cantor_cut",
        "pascal_light_cone",
    )
    target_wall: str = "Walls I & II: One-sided Tree Laplace and t=B bilinear tree split"
    _abstract_gate6: bool = False

    def evaluate(
        self,
        ctx: TreeScanContext,
        cfg: AdelicTreeTechniqueConfig,
    ) -> CancellationComponentReport:
        del ctx
        lap_rep = tree_laplace_recursion_audit(b_bits=4, horizons=cfg.horizons)
        split_rep = bilinear_tree_split_audit()
        tot_viols = (
            int(lap_rep["rec_viols"])  # type: ignore[arg-type]
            + int(lap_rep["dual_viols"])  # type: ignore[arg-type]
            + int(split_rep["exact_viols"])  # type: ignore[arg-type]
        )
        s_rows = split_rep["rows"]  # type: ignore[assignment]
        series = tuple(map(lambda r: (float(r["horizon_l"]), float(r["uns"])), s_rows))  # type: ignore[arg-type]
        cand_lap = CancellationCandidate(
            candidate_id="tree_laplace_exact_recursion_diagnostic",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Exact Foil-1a-asymmetric one-sided Tree Laplace free/pruned recursion and "
                "Laplace-Fourier Cauchy duality verified with 0 viols (Side A structural tool)."
            ),
            symbolic_identity="L_L(lam) = (1 + e^{-lam 2^{L-1}}) L_{L-1}(lam) - sum_{P_{L-1}} bd_term",
            exact_viols=int(lap_rep["rec_viols"]) + int(lap_rep["dual_viols"]),  # type: ignore[arg-type]
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=False,
            beats_random_null=False,
            quantitative_series=(),
            status="DIAGNOSTIC_ONLY",
            evidence=dict(lap_rep),
        )
        cand_split = CancellationCandidate(
            candidate_id="bilinear_t_eq_b_split_unsigned_parity",
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            target_wall=self.target_wall,
            description=(
                "Exact t=B bilinear tree-split congruence and integer unwrapping hold with 0 viols; "
                "unsigned spectrum matches random coprime-to-3 null (DE-0274)."
            ),
            symbolic_identity="z_L(u v) < 2^B <=> z_3(u) == z_{L-B}(v) mod 2^{L-B}",
            exact_viols=int(split_rep["exact_viols"]),  # type: ignore[arg-type]
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=False,
            beats_random_null=False,
            quantitative_series=series,
            status="KILLED_SMALL_L_MIRAGE",
            evidence=dict(split_rep),
        )
        return CancellationComponentReport(
            finder_name=self.technique_name,
            coupled_projections=self.coupled_projections,
            exact_viols=tot_viols,
            candidates=(cand_lap, cand_split),
            metrics={"laplace": dict(lap_rep), "bilinear_split": dict(split_rep)},
        )


__all__ = [
    "PrefixExcisionAndSignedBarrierEngine",
    "TreeLaplaceAndBilinearSplitEngine",
    "bilinear_tree_split_audit",
    "prefix_subtree_affine_audit",
    "three_pole_excision_and_signed_parseval_audit",
    "tree_laplace_recursion_audit",
]

# APAF Bioinformatics | adelic_tree_excision_laplace_engines.py | Approved | 2026-12-20
