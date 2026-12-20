"""Round 4 (Sub-wall B): Nonlinear quadratic Gauss, bilinear, and cross-adelic phase triage.

Tests phase-preserving nonlinear sums beyond `#614`/`#615` linear 50/50 Parseval equipartition:
1. Pure quadratic Gauss phases `Q_L^{(c)}(r)` (pre-killed Foil-1a reflection check).
2. Mixed quadratic-linear Gauss sums `G_L^{(c)}(r, s)` and chirped Plancherel window pairing.
3. Exact `O(L * 2^L)` FFT cross-leaf bilinear sums `B_L^{(c)}(r, s)` and midpoint-cousin sums.
4. Gate-6 cross-adelic `z_L(w) y_L(w)` and `z_L(w_1) y_L(w_2)` bilinear phases (breaking odd-`c`).
5. Surgical SymPy exact cyclotomic checks in `Q[x] / (x^{2^{L-1}} + 1)` at `L = 7, 8`.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import groupby, product
import math
import random
from typing import Dict, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .adelic_tree_representations import is_free_depth
from .domain_base import rref_rank_mod_or_frac
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    DEFAULT_RAY_ODD_A,
    NEG1_CYCLE_POLES,
)
from .fourier_2adic import radix2_fft
from .models import ShortcutMap
from .rapid_triage import TriageHypothesisSpec, TriageMetric
EXC_NEG1_CYCLES: frozenset = NEG1_CYCLE_POLES
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    QQ = DomainMatrix = None

ROUND04_FOILS: Tuple[Tuple[int, int, str], ...] = (
    (3, -1, "3x-1"),
    (3, 5, "3x+5"),
    (3, -23, "3x-23"),
    (3, 13, "3x+13"),
)
RAY_ODD_A: Tuple[int, ...] = DEFAULT_RAY_ODD_A


def _norm_unit_phase(num_mod_n: int, mod_n: int) -> complex:
    return cmath.rect(1.0, (2.0 * math.pi * float(num_mod_n % mod_n)) / float(mod_n))


def excised_1k_aperiodic_nodes(
    horizon_l: int,
    k_prefix: int | None = None,
    a_val: int = 3,
    c_val: int = 1,
) -> Tuple[Tuple[PrunedTreeNode, ...], Tuple[PrunedTreeNode, ...], Tuple[PrunedTreeNode, ...]]:
    """Return `(raw_nodes, aper_nodes, exc1k_nodes)` stripping `1^L`, repeated orbits, and `{1,5,17}`."""
    tree = ExactAdelicPrunedTree.build(horizon_l, a_val, c_val)
    raw_nodes = tree.leaves
    ones_full = (1,) * horizon_l
    k_eff = max(3, horizon_l // 2) if k_prefix is None else max(1, min(horizon_l, int(k_prefix)))
    ones_k = (1,) * k_eff
    sm = ShortcutMap(a_val, c_val) if (a_val == 3 and c_val == -1) else None

    def _keep_aper(node: PrunedTreeNode) -> bool:
        coord = node.coord
        if coord.word_bits == ones_full or (not coord.is_aperiodic):
            return False
        if sm is not None and any(map(lambda st: st in EXC_NEG1_CYCLES, sm.orbit(coord.z_address, horizon_l).states)):
            return False
        return True

    aper_nodes = tuple(filter(_keep_aper, raw_nodes))
    exc1k_nodes = tuple(filter(lambda n: n.coord.word_bits[:k_eff] != ones_k, aper_nodes))
    return (raw_nodes, aper_nodes, exc1k_nodes)


def _z_tuple(nodes: Sequence[PrunedTreeNode]) -> Tuple[int, ...]:
    return tuple(map(lambda n: n.coord.z_address, nodes))


def quadratic_gauss_sum(z_vals: Sequence[int], freq_r: int, horizon_l: int) -> complex:
    """Evaluate normalised pure quadratic Gauss sum `|Z|^{-1} sum_z e(r z^2 / 2^L)`."""
    if not z_vals:
        return 0.0j
    mod_l = 1 << horizon_l
    r_m = freq_r % mod_l
    tot = sum(map(lambda z: _norm_unit_phase((r_m * z * z) % mod_l, mod_l), z_vals), 0.0j)
    return tot / float(len(z_vals))


def mixed_gauss_sum(z_vals: Sequence[int], freq_r: int, freq_s: int, horizon_l: int) -> complex:
    """Evaluate normalised mixed Gauss sum `|Z|^{-1} sum_z e((r z^2 + s z) / 2^L)`."""
    if not z_vals:
        return 0.0j
    mod_l = 1 << horizon_l
    r_m, s_m = freq_r % mod_l, freq_s % mod_l
    tot = sum(map(lambda z: _norm_unit_phase((r_m * z * z + s_m * z) % mod_l, mod_l), z_vals), 0.0j)
    return tot / float(len(z_vals))


def _chirped_spectrum_fft(z_vals: Sequence[int], freq_r: int, horizon_l: int) -> Tuple[complex, ...]:
    """Return length-`2^L` spectrum `G_L(r, s)` for all `s` via one `radix2_fft`."""
    mod_l = 1 << horizon_l
    if not z_vals:
        return (0.0j,) * mod_l
    r_m = freq_r % mod_l
    buf = [0.0j] * mod_l

    def _put(acc: list, z: int) -> list:
        acc[z % mod_l] += _norm_unit_phase((r_m * z * z) % mod_l, mod_l)
        return acc

    vec = reduce(_put, z_vals, buf)
    inv_n = 1.0 / float(len(z_vals))
    return tuple(map(lambda v: v * inv_n, radix2_fft(vec)))


def bilinear_cross_leaf_sum_fft(
    z_vals: Sequence[int],
    freq_r: int,
    freq_s: int,
    horizon_l: int,
) -> complex:
    """Evaluate `|Z|^{-2} sum_{z1,z2} e((r z1 z2 + s(z1+z2)) / 2^L)` via one `radix2_fft`."""
    if not z_vals:
        return 0.0j
    mod_l = 1 << horizon_l
    r_m, s_m = freq_r % mod_l, freq_s % mod_l
    buf = [0.0j] * mod_l

    def _put(acc: list, z: int) -> list:
        acc[z % mod_l] += _norm_unit_phase((s_m * z) % mod_l, mod_l)
        return acc

    hat = radix2_fft(reduce(_put, z_vals, buf))
    tot = sum(map(lambda z1: _norm_unit_phase((s_m * z1) % mod_l, mod_l) * hat[(r_m * z1) % mod_l], z_vals), 0.0j)
    return tot / float(len(z_vals) * len(z_vals))


def _bilinear_direct(z_vals: Sequence[int], freq_r: int, freq_s: int, horizon_l: int) -> complex:
    if not z_vals:
        return 0.0j
    mod_l = 1 << horizon_l
    r_m, s_m = freq_r % mod_l, freq_s % mod_l
    tot = sum(
        map(lambda ab: _norm_unit_phase((r_m * ab[0] * ab[1] + s_m * (ab[0] + ab[1])) % mod_l, mod_l), product(z_vals, z_vals)),
        0.0j,
    )
    return tot / float(len(z_vals) * len(z_vals))


def midpoint_cousin_bilinear_sum(
    nodes: Sequence[PrunedTreeNode],
    freq_r: int,
    freq_s: int,
    horizon_l: int,
    split_depth: int | None = None,
) -> Tuple[complex, int]:
    """Evaluate prefix-split cousin bilinear sum `e((r z1 z2 + s(z2 - z1)) / 2^L)` loop-free."""
    d = max(1, min(horizon_l - 1, (horizon_l // 2) if split_depth is None else int(split_depth)))
    mod_l = 1 << horizon_l
    r_m, s_m = freq_r % mod_l, freq_s % mod_l
    ordered = sorted(nodes, key=lambda n: n.coord.word_bits[:d])

    def _bucket(item: Tuple[Tuple[int, ...], object]) -> Tuple[complex, int]:
        grp = tuple(item[1])  # type: ignore[arg-type]
        left = tuple(map(lambda n: n.coord.z_address, filter(lambda n: n.coord.word_bits[d] == 0, grp)))
        right = tuple(map(lambda n: n.coord.z_address, filter(lambda n: n.coord.word_bits[d] == 1, grp)))
        if not left or not right:
            return (0.0j, 0)
        tot = sum(
            map(lambda lr: _norm_unit_phase((r_m * lr[0] * lr[1] + s_m * (lr[1] - lr[0])) % mod_l, mod_l), product(left, right)),
            0.0j,
        )
        return (tot, len(left) * len(right))

    parts = tuple(map(_bucket, groupby(ordered, key=lambda n: n.coord.word_bits[:d])))
    tot_sum = sum(map(lambda p: p[0], parts), 0.0j)
    tot_cnt = sum(map(lambda p: p[1], parts))
    return ((tot_sum / float(tot_cnt)) if tot_cnt > 0 else 0.0j, tot_cnt)


def cross_adelic_bilinear_sums_fft(
    nodes: Sequence[PrunedTreeNode],
    freq_r: int,
    horizon_l: int,
) -> Tuple[complex, complex]:
    """Return `(psi_diag, xi_cross)` for `z_L(w) y_L(w)` and `z_L(w_1) y_L(w_2)` via `radix2_fft`."""
    if not nodes:
        return (0.0j, 0.0j)
    mod_l = 1 << horizon_l
    r_m = freq_r % mod_l
    n_c = len(nodes)
    psi = sum(
        map(lambda n: _norm_unit_phase((r_m * n.coord.z_address * n.coord.x_state) % mod_l, mod_l), nodes),
        0.0j,
    ) / float(n_c)
    buf = [0.0j] * mod_l

    def _put_y(acc: list, node: PrunedTreeNode) -> list:
        acc[node.coord.x_state % mod_l] += 1.0
        return acc

    hat_y = radix2_fft(reduce(_put_y, nodes, buf))
    xi = sum(map(lambda n: hat_y[(r_m * n.coord.z_address) % mod_l], nodes), 0.0j) / float(n_c * n_c)
    return (psi, xi)


def _cross_adelic_direct_xi(z_vals: Sequence[int], y_vals: Sequence[int], freq_r: int, horizon_l: int) -> complex:
    if not z_vals or not y_vals:
        return 0.0j
    mod_l = 1 << horizon_l
    r_m = freq_r % mod_l
    tot = sum(map(lambda zy: _norm_unit_phase((r_m * zy[0] * zy[1]) % mod_l, mod_l), product(z_vals, y_vals)), 0.0j)
    return tot / float(len(z_vals) * len(y_vals))


def _cyclo_vec_from_exps(exps: Sequence[int], horizon_l: int) -> Tuple[int, ...]:
    mod_l = 1 << horizon_l
    m_deg = mod_l >> 1
    buf = [0] * m_deg

    def _add(acc: list, e_raw: int) -> list:
        e_m = e_raw % mod_l
        if e_m < m_deg:
            acc[e_m] += 1
        else:
            acc[e_m - m_deg] -= 1
        return acc

    return tuple(reduce(_add, exps, buf))


def _cyclo_conj(vec: Tuple[int, ...]) -> Tuple[int, ...]:
    m_deg = len(vec)
    return (vec[0],) + tuple(map(lambda j: -vec[m_deg - j], range(1, m_deg)))


def _cyclo_mul(u: Tuple[int, ...], v: Tuple[int, ...]) -> Tuple[int, ...]:
    m_deg = len(u)
    buf = [0] * m_deg

    def _add_pair(acc: list, ij: Tuple[int, int]) -> list:
        i, j = ij
        val = u[i] * v[j]
        if val != 0:
            idx = i + j
            if idx < m_deg:
                acc[idx] += val
            else:
                acc[idx - m_deg] -= val
        return acc

    return tuple(reduce(_add_pair, product(range(m_deg), range(m_deg)), buf))


def _cyclo_eval(vec: Tuple[int, ...], horizon_l: int) -> complex:
    mod_l = 1 << horizon_l
    return sum(map(lambda jv: complex(jv[1]) * _norm_unit_phase(jv[0], mod_l), enumerate(vec)), 0.0j)


def _cyclo_sub(u: Tuple[int, ...], v: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(map(lambda ab: ab[0] - ab[1], zip(u, v)))


def _rank_nullity_q(col_vecs: Tuple[Tuple[int, ...], ...]) -> Tuple[int, int]:
    if not col_vecs:
        return (0, 0)
    n_cols, n_rows = len(col_vecs), len(col_vecs[0])
    rows = tuple(map(lambda r: tuple(map(lambda c: col_vecs[c][r], range(n_cols))), range(n_rows)))
    if HAS_SYMPY:
        dm = DomainMatrix(list(map(lambda r: list(map(QQ, r)), rows)), (n_rows, n_cols), QQ)
        _rref, pivots = dm.rref()
        rk = len(pivots)
        return (rk, n_cols - rk)
    rk, _pivs, _det = rref_rank_mod_or_frac(rows, n_cols, mod_p=None)
    return (rk, n_cols - rk)


@dataclass(frozen=True)
class NonlinearCyclotomicResult:
    """Exact small-`L` (`L = 7, 8`) cyclotomic identities, norms, and `Q`-ranks."""

    horizon_l: int
    degree_m: int
    k_prefix: int
    has_sympy: bool
    pure_q_raw_refl_viols: int
    pure_q_pole_diff_viols: int
    pure_q_mod8_support_viols: int
    mixed_g_raw_refl_viols: int
    mixed_g_odd_c_scale_viols: int
    mixed_g_norm_asym_count: int
    cross_adelic_refl_viols: int
    fft_vs_cyclo_max_err: float
    ranks_v4: Dict[str, Tuple[int, int]]
    ranks_v6: Dict[str, Tuple[int, int]]
    exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l, "degree_m": self.degree_m, "k_prefix": self.k_prefix,
            "has_sympy": self.has_sympy, "pure_q_raw_refl_viols": self.pure_q_raw_refl_viols,
            "pure_q_pole_diff_viols": self.pure_q_pole_diff_viols, "pure_q_mod8_support_viols": self.pure_q_mod8_support_viols,
            "mixed_g_raw_refl_viols": self.mixed_g_raw_refl_viols, "mixed_g_odd_c_scale_viols": self.mixed_g_odd_c_scale_viols,
            "mixed_g_norm_asym_count": self.mixed_g_norm_asym_count, "cross_adelic_refl_viols": self.cross_adelic_refl_viols,
            "fft_vs_cyclo_max_err": self.fft_vs_cyclo_max_err,
            "ranks_v4": {k: list(v) for k, v in self.ranks_v4.items()},
            "ranks_v6": {k: list(v) for k, v in self.ranks_v6.items()},
            "exact_viols": self.exact_viols,
        }


class NonlinearCyclotomicEngine(BaseSymbolicTriageEngine):
    """Surgical `Q[x] / (x^{2^{L-1}} + 1)` engine for `Q_L`, `G_L`, `B_L`, and `Psi_L`."""

    @staticmethod
    def analyse(horizon_l: int = 7, k_prefix: int | None = None) -> NonlinearCyclotomicResult:
        eff_l = max(5, min(8, int(horizon_l)))
        mod_l = 1 << eff_l
        m_deg = mod_l >> 1
        k_eff = max(3, eff_l // 2) if k_prefix is None else max(1, min(eff_l, int(k_prefix)))
        p_raw, p_ap, p_1k = excised_1k_aperiodic_nodes(eff_l, k_eff, 3, 1)
        n_raw, n_ap, n_1k = excised_1k_aperiodic_nodes(eff_l, k_eff, 3, -1)
        p5_raw, _p5_ap, _p5_1k = excised_1k_aperiodic_nodes(eff_l, k_eff, 3, 5)
        m23_raw, _m23_ap, _m23_1k = excised_1k_aperiodic_nodes(eff_l, k_eff, 3, -23)
        zp_raw, zp_ap, zp_1k = _z_tuple(p_raw), _z_tuple(p_ap), _z_tuple(p_1k)
        zn_raw, zn_ap, zn_1k = _z_tuple(n_raw), _z_tuple(n_ap), _z_tuple(n_1k)
        ones_k = (1,) * k_eff
        z_sym_p = _z_tuple(tuple(filter(lambda n: n.coord.word_bits[:k_eff] != ones_k, p_raw)))
        z_sym_n = _z_tuple(tuple(filter(lambda n: n.coord.word_bits[:k_eff] != ones_k, n_raw)))
        z5_raw, z23_raw = _z_tuple(p5_raw), _z_tuple(m23_raw)
        pole_p = tuple(set(zp_raw) - set(zp_ap))
        pole_n = tuple(set(zn_raw) - set(zn_ap))

        def _check_ray(av: Tuple[int, int]) -> Tuple[int, int, int, int, int, int, int, float]:
            a_v, v_e = av
            r_v = (a_v * (3 ** v_e)) % mod_l
            s_v = (3 ** v_e) % mod_l
            qp_r = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z, zp_raw)), eff_l)
            qn_r = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z, zn_raw)), eff_l)
            qp_k = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z, z_sym_p)), eff_l)
            qn_k = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z, z_sym_n)), eff_l)
            pq_refl = (0 if qp_r == qn_r else 1) + (0 if qp_k == qn_k else 1)
            qp_a = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z, zp_ap)), eff_l)
            qn_a = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z, zn_ap)), eff_l)
            pole_d = _cyclo_sub(
                _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z, pole_n)), eff_l),
                _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z, pole_p)), eff_l),
            )
            pq_pole = 0 if _cyclo_sub(qp_a, qn_a) == pole_d else 1
            pq_m8 = sum(map(lambda jv: 1 if (jv[1] != 0 and (jv[0] % 8) != (r_v % 8)) else 0, enumerate(qp_a)))
            gp_r = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z + s_v * z, zp_raw)), eff_l)
            gn_r = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z + s_v * z, zn_raw)), eff_l)
            gp_ms = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z - s_v * z, zp_raw)), eff_l)
            mg_refl = 0 if gn_r == gp_ms else 1
            g5 = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z + s_v * z, z5_raw)), eff_l)
            g5_sc = _cyclo_vec_from_exps(tuple(map(lambda z: 25 * r_v * z * z + 5 * s_v * z, zp_raw)), eff_l)
            g23 = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z + s_v * z, z23_raw)), eff_l)
            g23_sc = _cyclo_vec_from_exps(tuple(map(lambda z: 529 * r_v * z * z - 23 * s_v * z, zp_raw)), eff_l)
            mg_sc = (0 if g5 == g5_sc else 1) + (0 if g23 == g23_sc else 1)
            gp_a = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z + s_v * z, zp_ap)), eff_l)
            gn_a = _cyclo_vec_from_exps(tuple(map(lambda z: r_v * z * z + s_v * z, zn_ap)), eff_l)
            asym = 1 if _cyclo_mul(gp_a, _cyclo_conj(gp_a)) != _cyclo_mul(gn_a, _cyclo_conj(gn_a)) else 0
            psi_n = _cyclo_vec_from_exps(tuple(map(lambda n: r_v * n.coord.z_address * n.coord.x_state, n_raw)), eff_l)
            psi_tw = _cyclo_vec_from_exps(
                tuple(map(lambda n: r_v * (n.coord.z_address * n.coord.x_state - (3 ** n.coord.odd_steps_m) * n.coord.z_address), p_raw)),
                eff_l,
            )
            ca_refl = 0 if psi_n == psi_tw else 1
            err_g = abs((_cyclo_eval(gp_a, eff_l) / float(len(zp_ap))) - mixed_gauss_sum(zp_ap, r_v, s_v, eff_l))
            bp_a = _cyclo_vec_from_exps(tuple(map(lambda ab: r_v * ab[0] * ab[1] + s_v * (ab[0] + ab[1]), product(zp_ap, zp_ap))), eff_l)
            err_b = abs((_cyclo_eval(bp_a, eff_l) / float(len(zp_ap) ** 2)) - bilinear_cross_leaf_sum_fft(zp_ap, r_v, s_v, eff_l))
            psi_a = _cyclo_vec_from_exps(tuple(map(lambda n: r_v * n.coord.z_address * n.coord.x_state, p_ap)), eff_l)
            err_p = abs((_cyclo_eval(psi_a, eff_l) / float(len(p_ap))) - cross_adelic_bilinear_sums_fft(p_ap, r_v, eff_l)[0])
            return (pq_refl, pq_pole, pq_m8, mg_refl, mg_sc, asym, ca_refl, max(err_g, err_b, err_p))

        checks = tuple(map(_check_ray, product(RAY_ODD_A, (0, 1, 2, 3))))
        pq_refl_v = sum(map(lambda t: t[0], checks))
        pq_pole_v = sum(map(lambda t: t[1], checks))
        pq_m8_v = sum(map(lambda t: t[2], checks))
        mg_refl_v = sum(map(lambda t: t[3], checks))
        mg_sc_v = sum(map(lambda t: t[4], checks))
        asym_cnt = sum(map(lambda t: t[5], checks))
        ca_refl_v = sum(map(lambda t: t[6], checks))
        max_err = max(map(lambda t: t[7], checks))

        def _ranks(v_rng: Tuple[int, ...]) -> Dict[str, Tuple[int, int]]:
            rs = tuple(map(lambda v: (5 * (3 ** v)) % mod_l, v_rng))
            ss = tuple(map(lambda v: (3 ** v) % mod_l, v_rng))
            gp = tuple(map(lambda rs_i: _cyclo_vec_from_exps(tuple(map(lambda z: rs_i[0] * z * z + rs_i[1] * z, zp_ap)), eff_l), zip(rs, ss)))
            gn = tuple(map(lambda rs_i: _cyclo_vec_from_exps(tuple(map(lambda z: rs_i[0] * z * z + rs_i[1] * z, zn_ap)), eff_l), zip(rs, ss)))
            gk = tuple(map(lambda rs_i: _cyclo_vec_from_exps(tuple(map(lambda z: rs_i[0] * z * z + rs_i[1] * z, zp_1k)), eff_l), zip(rs, ss)))
            bp = tuple(map(lambda rs_i: _cyclo_vec_from_exps(tuple(map(lambda ab: rs_i[0] * ab[0] * ab[1] + rs_i[1] * (ab[0] + ab[1]), product(zp_ap, zp_ap))), eff_l), zip(rs, ss)))
            bn = tuple(map(lambda rs_i: _cyclo_vec_from_exps(tuple(map(lambda ab: rs_i[0] * ab[0] * ab[1] + rs_i[1] * (ab[0] + ab[1]), product(zn_ap, zn_ap))), eff_l), zip(rs, ss)))
            pp = tuple(map(lambda rv: _cyclo_vec_from_exps(tuple(map(lambda n: rv * n.coord.z_address * n.coord.x_state, p_ap)), eff_l), rs))
            pn = tuple(map(lambda rv: _cyclo_vec_from_exps(tuple(map(lambda n: rv * n.coord.z_address * n.coord.x_state, n_ap)), eff_l), rs))
            return {
                "G_pos": _rank_nullity_q(gp),
                "Delta_G": _rank_nullity_q(tuple(map(lambda ab: _cyclo_sub(ab[0], ab[1]), zip(gp, gn)))),
                "G_exc1k": _rank_nullity_q(gk),
                "B_pos": _rank_nullity_q(bp),
                "Delta_B": _rank_nullity_q(tuple(map(lambda ab: _cyclo_sub(ab[0], ab[1]), zip(bp, bn)))),
                "Psi_pos": _rank_nullity_q(pp),
                "Delta_Psi": _rank_nullity_q(tuple(map(lambda ab: _cyclo_sub(ab[0], ab[1]), zip(pp, pn)))),
            }

        rk4 = _ranks((0, 1, 2, 3))
        rk6 = _ranks((0, 1, 2, 3, 4, 5))
        err_v = 0 if max_err < 1e-10 else 1
        tot_v = pq_refl_v + pq_pole_v + pq_m8_v + mg_refl_v + mg_sc_v + ca_refl_v + err_v
        return NonlinearCyclotomicResult(
            eff_l, m_deg, k_eff, HAS_SYMPY, pq_refl_v, pq_pole_v, pq_m8_v, mg_refl_v, mg_sc_v,
            asym_cnt, ca_refl_v, max_err, rk4, rk6, tot_v,
        )


def _sample_random_z(horizon_l: int, count: int, mode: str, seed: int) -> Tuple[int, ...]:
    rng = random.Random(seed)
    mod_l = 1 << horizon_l
    if mode == "mod4_3":
        pool = tuple(range(3, mod_l, 4))
    elif mode == "mod4_1":
        pool = tuple(range(1, mod_l, 4))
    elif mode == "1k_hole":
        k_eff = max(3, horizon_l // 2)
        mask_k = (1 << k_eff) - 1
        pool = tuple(filter(lambda z: (z & mask_k) != mask_k, range(3, mod_l, 4)))
    else:
        pool = tuple(range(1, mod_l, 2))
    eff_k = max(1, min(len(pool), count))
    return tuple(sorted(rng.sample(pool, eff_k)))


def _verify_chirp_parseval(z_vals: Sequence[int], freq_r: int, horizon_l: int) -> int:
    spec = _chirped_spectrum_fft(z_vals, freq_r, horizon_l)
    even_bal = sum(map(lambda s: (spec[s].real ** 2) - (spec[s].imag ** 2), range(0, len(spec), 2)))
    odd_bal = sum(map(lambda s: (spec[s].real ** 2) - (spec[s].imag ** 2), range(1, len(spec), 2)))
    return 0 if (abs(even_bal) < 1e-8 and abs(odd_bal) < 1e-8) else 1


def _chirped_plancherel_metrics(z_vals: Sequence[int], freq_r: int, horizon_l: int) -> Tuple[float, int]:
    """Return `(signed_cancel_ratio, plancherel_viols)` at `W = 2^{floor(L/2)}`."""
    mod_l, w_lim, r_m = 1 << horizon_l, 1 << (horizon_l // 2), freq_r % (1 << horizon_l)
    g_hat = _chirped_spectrum_fft(z_vals, r_m, horizon_l)
    w_vec = tuple(map(lambda z: _norm_unit_phase((-r_m * z * z) % mod_l, mod_l) if (0 < z < w_lim and (z & 1) == 1) else 0.0j, range(mod_l)))
    w_hat = radix2_fft(w_vec)
    lhs = float(sum(map(lambda z: 1 if (0 < z < w_lim and (z & 1) == 1) else 0, z_vals)))
    terms = tuple(map(lambda s: w_hat[(-s) % mod_l] * g_hat[s], range(mod_l)))
    rhs = (float(len(z_vals)) / float(mod_l)) * sum(terms, 0.0j)
    viols = 0 if (abs(rhs.real - lhs) < 1e-7 and abs(rhs.imag) < 1e-7) else 1
    non0 = terms[1:]
    den = sum(map(abs, non0))
    return ((abs(sum(non0, 0.0j)) / den) if den > 1e-12 else 0.0, viols)


def _chirp_odd_peak(z_vals: Sequence[int], rv: int, horizon_l: int) -> float:
    spec = _chirped_spectrum_fft(z_vals, rv, horizon_l)
    return max(map(lambda s: abs(spec[s]), range(1, len(spec), 2)))


def _gauss_chirp_summary(z_vals: Sequence[int], horizon_l: int, c_rescale: int = 1) -> Dict[str, object]:
    mod_l = 1 << horizon_l
    m0 = max(2, int(horizon_l * 0.6309297535714575))
    inv_c = pow(c_rescale, -1, mod_l)
    inv_c2 = (inv_c * inv_c) % mod_l
    eff_r = tuple(map(lambda rv: (rv * inv_c2) % mod_l, (1, (3 ** max(0, m0 - 2)) % mod_l, (5 * (3 ** max(0, m0 - 2))) % mod_l)))
    lin_peak = _chirp_odd_peak(z_vals, 0, horizon_l)
    best_peak = min(map(lambda rv: _chirp_odd_peak(z_vals, rv, horizon_l), eff_r))
    ray_vals = tuple(map(lambda av: mixed_gauss_sum(z_vals, (av[0] * (3 ** av[1]) * inv_c2) % mod_l, ((3 ** av[1]) * inv_c) % mod_l, horizon_l), product(RAY_ODD_A, (0, 1, 2, 3))))
    ray_sum_re = sum(map(lambda c: c.real, ray_vals))
    ray_mean_abs = sum(map(abs, ray_vals)) / float(len(ray_vals))
    cxl_lin, pv0 = _chirped_plancherel_metrics(z_vals, 0, horizon_l)
    cxl_ch, pv1 = _chirped_plancherel_metrics(z_vals, eff_r[1], horizon_l)
    return {
        "lin_peak": lin_peak, "chirp_peak_min": best_peak,
        "deflation_ratio": (best_peak / lin_peak) if lin_peak > 1e-12 else 0.0,
        "ray_sum_re": ray_sum_re, "ray_mean_abs": ray_mean_abs,
        "cxl_lin": cxl_lin, "cxl_chirp": cxl_ch, "planch_viols": pv0 + pv1,
    }


def _bilin_summary(nodes: Sequence[PrunedTreeNode] | None, z_vals: Sequence[int], horizon_l: int, c_rescale: int = 1, check_direct: bool = False) -> Dict[str, object]:
    mod_l = 1 << horizon_l
    inv_c = pow(c_rescale, -1, mod_l)
    inv_c2 = (inv_c * inv_c) % mod_l
    pairs = tuple(product(RAY_ODD_A, (0, 1, 2, 3)))

    def _eval_p(av: Tuple[int, int]) -> Tuple[complex, int]:
        rv, sv = (av[0] * (3 ** av[1]) * inv_c2) % mod_l, ((3 ** av[1]) * inv_c) % mod_l
        bv = bilinear_cross_leaf_sum_fft(z_vals, rv, sv, horizon_l)
        err = (0 if abs(bv - _bilinear_direct(z_vals, rv, sv, horizon_l)) < 1e-10 else 1) if (check_direct and av in ((1, 0), (5, 1))) else 0
        return (bv, err)

    res = tuple(map(_eval_p, pairs))
    vals = tuple(map(lambda t: t[0], res))
    mid_val, mid_cnt = midpoint_cousin_bilinear_sum(nodes, (5 * inv_c2) % mod_l, inv_c, horizon_l) if nodes is not None else (0.0j, 0)
    return {
        "mean_abs": sum(map(abs, vals)) / float(len(vals)), "max_abs": max(map(abs, vals)),
        "sum_re": sum(map(lambda c: c.real, vals)), "midpoint_abs": abs(mid_val),
        "midpoint_pairs": mid_cnt, "exact_viols": sum(map(lambda t: t[1], res)),
    }


def _cross_adelic_summary(nodes: Sequence[PrunedTreeNode], horizon_l: int, check_direct: bool = False) -> Dict[str, object]:
    mod_l = 1 << horizon_l
    pairs = tuple(product(RAY_ODD_A, (0, 1, 2, 3)))
    z_list, y_list = tuple(map(lambda n: n.coord.z_address, nodes)), tuple(map(lambda n: n.coord.x_state, nodes))

    def _eval_r(av: Tuple[int, int]) -> Tuple[complex, complex, int]:
        rv = (av[0] * (3 ** av[1])) % mod_l
        psi, xi = cross_adelic_bilinear_sums_fft(nodes, rv, horizon_l)
        err = (0 if abs(xi - _cross_adelic_direct_xi(z_list, y_list, rv, horizon_l)) < 1e-10 else 1) if (check_direct and av in ((1, 0), (5, 1))) else 0
        return (psi, xi, err)

    res = tuple(map(_eval_r, pairs))
    psis, xis = tuple(map(lambda t: t[0], res)), tuple(map(lambda t: t[1], res))
    return {
        "psi_mean_abs": sum(map(abs, psis)) / float(len(psis)), "psi_max_abs": max(map(abs, psis)),
        "psi_sum_re": sum(map(lambda c: c.real, psis)), "xi_mean_abs": sum(map(abs, xis)) / float(len(xis)),
        "xi_max_abs": max(map(abs, xis)), "exact_viols": sum(map(lambda t: t[2], res)),
    }


def _shuffled_y_summary(nodes: Sequence[PrunedTreeNode], horizon_l: int, seed: int) -> Dict[str, object]:
    rng = random.Random(seed)
    z_list, y_perm = tuple(map(lambda n: n.coord.z_address, nodes)), list(map(lambda n: n.coord.x_state, nodes))
    rng.shuffle(y_perm)
    mod_l = 1 << horizon_l
    pairs = tuple(product(RAY_ODD_A, (0, 1, 2, 3)))
    psis = tuple(map(lambda av: sum(map(lambda zy: _norm_unit_phase(((av[0] * (3 ** av[1])) % mod_l) * zy[0] * zy[1], mod_l), zip(z_list, y_perm)), 0.0j) / float(len(z_list)), pairs))
    return {"psi_mean_abs": sum(map(abs, psis)) / float(len(psis)), "psi_max_abs": max(map(abs, psis)), "psi_sum_re": sum(map(lambda c: c.real, psis))}


def _audit_horizon_full(horizon_l: int, seed: int) -> Dict[str, object]:
    k_eff = max(3, horizon_l // 2)
    p_raw, p_ap, p_1k = excised_1k_aperiodic_nodes(horizon_l, k_eff, 3, 1)
    n_raw, n_ap, n_1k = excised_1k_aperiodic_nodes(horizon_l, k_eff, 3, -1)
    zp_ap, zp_1k = _z_tuple(p_ap), _z_tuple(p_1k)
    zn_ap, zn_1k = _z_tuple(n_ap), _z_tuple(n_1k)
    cp_viols = _verify_chirp_parseval(zp_ap, 5, horizon_l) + _verify_chirp_parseval(zp_1k, 1, horizon_l)
    r_m4 = _sample_random_z(horizon_l, len(zp_ap), "mod4_3", seed + 100 + horizon_l)
    r_1kh = _sample_random_z(horizon_l, len(zp_1k), "1k_hole", seed + 200 + horizon_l)
    r_unc = _sample_random_z(horizon_l, len(zp_ap), "uncon", seed + 300 + horizon_l)
    chk_d = horizon_l <= 8

    g_pos_ap = _gauss_chirp_summary(zp_ap, horizon_l, 1)
    g_neg_ap = _gauss_chirp_summary(zn_ap, horizon_l, 1)
    g_pos_1k = _gauss_chirp_summary(zp_1k, horizon_l, 1)
    g_neg_1k = _gauss_chirp_summary(zn_1k, horizon_l, 1)
    g_rnd_m4 = _gauss_chirp_summary(r_m4, horizon_l, 1)
    g_rnd_1kh = _gauss_chirp_summary(r_1kh, horizon_l, 1)
    g_rnd_unc = _gauss_chirp_summary(r_unc, horizon_l, 1)

    b_pos_ap = _bilin_summary(p_ap, zp_ap, horizon_l, 1, chk_d)
    b_neg_ap = _bilin_summary(n_ap, zn_ap, horizon_l, 1, chk_d)
    b_pos_1k = _bilin_summary(p_1k, zp_1k, horizon_l, 1, False)
    b_neg_1k = _bilin_summary(n_1k, zn_1k, horizon_l, 1, False)
    b_rnd_m4 = _bilin_summary(None, r_m4, horizon_l, 1, False)
    b_rnd_1kh = _bilin_summary(None, r_1kh, horizon_l, 1, False)

    ca_pos = _cross_adelic_summary(p_ap, horizon_l, chk_d)
    ca_neg = _cross_adelic_summary(n_ap, horizon_l, chk_d)
    ca_shuf = _shuffled_y_summary(p_ap, horizon_l, seed + 400 + horizon_l)

    def _foil_row(spec: Tuple[int, int, str]) -> Tuple[str, Dict[str, object]]:
        av, cv, label = spec
        _fr, f_ap, _fk = excised_1k_aperiodic_nodes(horizon_l, k_eff, av, cv)
        zf = _z_tuple(f_ap)
        return (
            label,
            {
                "n_aper": len(f_ap), "gauss_raw": _gauss_chirp_summary(zf, horizon_l, 1),
                "gauss_rescaled": _gauss_chirp_summary(zf, horizon_l, cv), "bilin_raw": _bilin_summary(f_ap, zf, horizon_l, 1, False),
                "bilin_rescaled": _bilin_summary(f_ap, zf, horizon_l, cv, False), "cross_adelic": _cross_adelic_summary(f_ap, horizon_l, False),
            },
        )

    foil_rows = dict(map(_foil_row, ROUND04_FOILS))
    pv_tot = (
        cp_viols
        + int(g_pos_ap["planch_viols"]) + int(g_neg_ap["planch_viols"])
        + int(g_pos_1k["planch_viols"]) + int(g_neg_1k["planch_viols"])
        + int(b_pos_ap["exact_viols"]) + int(b_neg_ap["exact_viols"])
        + int(ca_pos["exact_viols"]) + int(ca_neg["exact_viols"])
    )
    return {
        "horizon_l": horizon_l, "k_prefix": k_eff, "is_free_l_minus_1": is_free_depth(horizon_l - 1, 3),
        "counts": {"raw_pos": len(p_raw), "ap_pos": len(p_ap), "k1_pos": len(p_1k), "raw_neg": len(n_raw), "ap_neg": len(n_ap), "k1_neg": len(n_1k)},
        "gauss": {"pos_ap": g_pos_ap, "neg_ap": g_neg_ap, "pos_1k": g_pos_1k, "neg_1k": g_neg_1k, "rnd_mod4": g_rnd_m4, "rnd_1kh": g_rnd_1kh, "rnd_uncon": g_rnd_unc},
        "bilin": {"pos_ap": b_pos_ap, "neg_ap": b_neg_ap, "pos_1k": b_pos_1k, "neg_1k": b_neg_1k, "rnd_mod4": b_rnd_m4, "rnd_1kh": b_rnd_1kh},
        "cross_adelic": {"pos_ap": ca_pos, "neg_ap": ca_neg, "shuffled_y": ca_shuf},
        "foils": foil_rows, "chirp_parseval_viols": cp_viols, "exact_viols": pv_tot,
    }


def _eval_r04_gauss_chirp(lv: int, _p: ExactAdelicPrunedTree, _n: ExactAdelicPrunedTree, null_z: Tuple[int, ...]) -> TriageMetric:
    _, p_ap, _ = excised_1k_aperiodic_nodes(lv, None, 3, 1)
    _, n_ap, _ = excised_1k_aperiodic_nodes(lv, None, 3, -1)
    _, f5_ap, _ = excised_1k_aperiodic_nodes(lv, None, 3, 5)
    zp, zn, z5 = _z_tuple(p_ap), _z_tuple(n_ap), _z_tuple(f5_ap)
    gp = _gauss_chirp_summary(zp, lv, 1)
    gn = _gauss_chirp_summary(zn, lv, -1)
    g5 = _gauss_chirp_summary(z5, lv, 5)
    gr = _gauss_chirp_summary(_sample_random_z(lv, len(zp), "mod4_3", 900 + lv), lv, 1)
    viols = _verify_chirp_parseval(zp, 5, lv) + int(gp["planch_viols"]) + int(gn["planch_viols"])
    return TriageMetric(lv, float(gp["deflation_ratio"]), float(gn["deflation_ratio"]), float(gr["deflation_ratio"]), float(g5["deflation_ratio"]), {"exact_viols": viols, "null_uncon_len": len(null_z), "pos_cxl_chirp": gp["cxl_chirp"], "neg_cxl_chirp": gn["cxl_chirp"], "foil5_rescaled": g5["deflation_ratio"]})


def _eval_r04_bilin_aff(lv: int, _p: ExactAdelicPrunedTree, _n: ExactAdelicPrunedTree, _null_z: Tuple[int, ...]) -> TriageMetric:
    _, p_ap, _ = excised_1k_aperiodic_nodes(lv, None, 3, 1)
    _, n_ap, _ = excised_1k_aperiodic_nodes(lv, None, 3, -1)
    _, f5_ap, _ = excised_1k_aperiodic_nodes(lv, None, 3, 5)
    zp, zn, z5 = _z_tuple(p_ap), _z_tuple(n_ap), _z_tuple(f5_ap)
    bp = _bilin_summary(p_ap, zp, lv, 1, lv <= 8)
    bn = _bilin_summary(n_ap, zn, lv, -1, lv <= 8)
    b5 = _bilin_summary(f5_ap, z5, lv, 5, False)
    br = _bilin_summary(None, _sample_random_z(lv, len(zp), "mod4_3", 1000 + lv), lv, 1, False)
    return TriageMetric(lv, float(bp["mean_abs"]), float(bn["mean_abs"]), float(br["mean_abs"]), float(b5["mean_abs"]), {"exact_viols": int(bp["exact_viols"]) + int(bn["exact_viols"]), "pos_midpoint": bp["midpoint_abs"], "neg_midpoint": bn["midpoint_abs"], "foil5_rescaled": b5["mean_abs"]})


def _eval_r04_cross_adelic(lv: int, _p: ExactAdelicPrunedTree, _n: ExactAdelicPrunedTree, _null_z: Tuple[int, ...]) -> TriageMetric:
    _, p_ap, _ = excised_1k_aperiodic_nodes(lv, None, 3, 1)
    _, n_ap, _ = excised_1k_aperiodic_nodes(lv, None, 3, -1)
    _, f5_ap, _ = excised_1k_aperiodic_nodes(lv, None, 3, 5)
    cp = _cross_adelic_summary(p_ap, lv, lv <= 8)
    cn = _cross_adelic_summary(n_ap, lv, lv <= 8)
    c5 = _cross_adelic_summary(f5_ap, lv, False)
    cs = _shuffled_y_summary(p_ap, lv, 1100 + lv)
    return TriageMetric(lv, float(cp["psi_mean_abs"]), float(cn["psi_mean_abs"]), float(cs["psi_mean_abs"]), float(c5["psi_mean_abs"]), {"exact_viols": int(cp["exact_viols"]) + int(cn["exact_viols"]), "pos_xi": cp["xi_mean_abs"], "neg_xi": cn["xi_mean_abs"], "shuffled_y": cs["psi_mean_abs"], "foil5": c5["psi_mean_abs"]})


def round04_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return the three Round 4 Sub-wall B nonlinear Gauss/bilinear rapid-triage specs."""
    return (
        TriageHypothesisSpec("R04-GAUSS-CHIRP", "B", "Mixed quadratic-linear Gauss chirp spike deflation vs mod4/odd-c rescaled controls", True, "smaller", _eval_r04_gauss_chirp),
        TriageHypothesisSpec("R04-BILIN-AFF", "B", "Exact FFT inhomogeneous cross-leaf bilinear sum vs mod4/odd-c rescaled controls", True, "smaller", _eval_r04_bilin_aff),
        TriageHypothesisSpec("R04-CROSS-ADELIC", "B", "Gate-6 cross-adelic z_L(w)*y_L(w) phase cancellation vs 3x-1, 3x+5, and shuffled-y null", True, "smaller", _eval_r04_cross_adelic),
    )


@dataclass(frozen=True)
class NonlinearGaussBilinearConfig:
    """Configuration for Round 4 full-scale nonlinear Gauss/bilinear/cross-adelic triage."""

    sym_horizons: Tuple[int, ...] = (7, 8)
    scale_horizons: Tuple[int, ...] = (7, 8, 9, 10, 11, 12, 13, 14)
    seed: int = 42


@dataclass(frozen=True)
class NonlinearGaussBilinearReport:
    """Structured report covering Round 4 Audits 1-4."""

    audit_4_cyclotomic: Tuple[Dict[str, object], ...]
    audit_1_2_3_horizons: Tuple[Dict[str, object], ...]
    exact_viols: int
    separates_champions_from_foils: bool
    collatz_conjecture_closed: bool

    def to_dict(self) -> Dict[str, object]:
        return {
            "audit_4_cyclotomic": list(self.audit_4_cyclotomic),
            "audit_1_2_3_horizons": list(self.audit_1_2_3_horizons),
            "exact_viols": self.exact_viols,
            "separates_champions_from_foils": self.separates_champions_from_foils,
            "collatz_conjecture_closed": self.collatz_conjecture_closed,
        }


class NonlinearGaussBilinearEngine:
    """Pure-functional runner for Round 4 Audits 1-4."""

    @staticmethod
    def run_all(cfg: NonlinearGaussBilinearConfig | None = None) -> NonlinearGaussBilinearReport:
        use_cfg = cfg if cfg is not None else NonlinearGaussBilinearConfig()
        sym_rows = tuple(map(lambda lv: NonlinearCyclotomicEngine.analyse(lv).to_dict(), use_cfg.sym_horizons))
        scale_rows = tuple(map(lambda lv: _audit_horizon_full(lv, use_cfg.seed), use_cfg.scale_horizons))
        tot_viols = sum(map(lambda r: int(r["exact_viols"]), sym_rows)) + sum(map(lambda r: int(r["exact_viols"]), scale_rows))
        return NonlinearGaussBilinearReport(sym_rows, scale_rows, tot_viols, False, False)


class NonlinearGaussBilinearAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 4 nonlinear Gauss, bilinear, and cross-adelic triage."""

    def _default_config(self) -> NonlinearGaussBilinearConfig:
        return NonlinearGaussBilinearConfig()

    def _run_engine(self, config: object) -> object:
        return NonlinearGaussBilinearEngine.run_all(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round04_nonlinear_gauss_bilinear"


__all__ = [
    "NonlinearCyclotomicEngine",
    "NonlinearCyclotomicResult",
    "NonlinearGaussBilinearAnalyzer",
    "NonlinearGaussBilinearConfig",
    "NonlinearGaussBilinearEngine",
    "NonlinearGaussBilinearReport",
    "RAY_ODD_A",
    "ROUND04_FOILS",
    "bilinear_cross_leaf_sum_fft",
    "cross_adelic_bilinear_sums_fft",
    "excised_1k_aperiodic_nodes",
    "midpoint_cousin_bilinear_sum",
    "mixed_gauss_sum",
    "quadratic_gauss_sum",
    "round04_triage_specs",
]

# APAF Bioinformatics | round04_nonlinear_gauss_bilinear.py | Approved | 2026-12-21
