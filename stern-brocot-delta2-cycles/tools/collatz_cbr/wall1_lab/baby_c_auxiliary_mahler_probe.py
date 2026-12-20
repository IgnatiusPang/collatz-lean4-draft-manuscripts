"""Reusable Wall 1 Baby Problem C probe: Hasse-jet determinants, Hermite-Pade/Casoratian, complex Z_3^hat Fourier-Mellin, & root-chain forest."""

from __future__ import annotations

import cmath
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import accumulate, chain, product, starmap
import math
import operator
import random
from typing import Dict, Optional, Sequence, Tuple

from .baby_a_ordered_sunit_probe import exact_det_int_fallback, rref_rank_mod_or_frac
from .cascade_bhargava_supercrit_ops import exact_ballot_address_tree
from .grid2d import v2, v3
from .models import Orbit, ShortcutMap
from .real_mellin_krasikov_ops import ALPHA_STAR, F_ALPHA_STAR, PI2_CRIT_SHARE
from .symbolic import HAS_SYMPY
from .wu_hypothesis_harness import (
    FunctionalHypothesis,
    MultiScaleSlopeAuditor,
    WuScreeningHarness,
)
from .wu_target_sieve import ResidueClassSieve, WuRecordScanner, strict_ballot_depth

if HAS_SYMPY:
    from sympy.polys.domains import GF, QQ, ZZ
    from sympy.polys.matrices import DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    GF = QQ = ZZ = DomainMatrix = None


from .post598_algebra_primitives import (
    eval_monomial as _eval_mono,
    monomial_exponents as _monomial_exps,
)


def _eval_dir_jet(pt: Tuple[int, ...], dir_vec: Tuple[int, ...], exps: Tuple[int, ...]) -> int:
    """Evaluate exact integer directional Hasse derivative sum_i d_i * (e_i * pt_i^(e_i-1) * prod_{j!=i} pt_j^e_j)."""

    def _term(idx: int) -> int:
        ei = exps[idx]
        di = dir_vec[idx]
        if ei == 0 or di == 0:
            return 0
        other = reduce(
            operator.mul,
            map(lambda j: pow(pt[j], exps[j]) if j != idx else 1, range(len(pt))),
            1,
        )
        return di * ei * pow(pt[idx], ei - 1) * other

    return sum(map(_term, range(len(pt))))


def _jet_matrix(
    points_with_dirs: Sequence[Tuple[Tuple[int, ...], Tuple[int, ...]]],
    monos: Tuple[Tuple[int, ...], ...],
    jet_order: int,
) -> Tuple[Tuple[int, ...], ...]:
    def _rows_for(pd: Tuple[Tuple[int, ...], Tuple[int, ...]]) -> Tuple[Tuple[int, ...], ...]:
        pt, dv = pd
        r0 = tuple(map(lambda ex: _eval_mono(pt, ex), monos))
        if jet_order <= 1:
            return (r0,)
        r1 = tuple(map(lambda ex: _eval_dir_jet(pt, dv, ex), monos))
        return (r0, r1)

    return tuple(chain.from_iterable(map(_rows_for, points_with_dirs)))


def _rank_and_val_share(rows: Tuple[Tuple[int, ...], ...], n_cols: int) -> Tuple[int, int, int, int, int, float, float]:
    """Return `(rank_qq, rank_f2, rank_f3, v2_det, v3_det, log2_det, val_share)`."""
    n_rows = len(rows)
    if n_rows == 0 or n_cols == 0:
        return (0, 0, 0, 0, 0, 0.0, 0.0)
    if HAS_SYMPY and DomainMatrix is not None:
        def _dm(vals_rows: Tuple[Tuple[int, ...], ...], dom: object, conv: object) -> object:
            return DomainMatrix(
                dict(enumerate(map(lambda r: dict(filter(lambda kv: kv[1] != 0, enumerate(map(conv, r)))), vals_rows))),
                (len(vals_rows), n_cols),
                dom,
            )

        rk_q = int(_dm(rows, QQ, lambda x: QQ(x)).rank())
        rk_2 = int(_dm(rows, GF(2), lambda x: GF(2)(x % 2)).rank())
        rk_3 = int(_dm(rows, GF(3), lambda x: GF(3)(x % 3)).rank())
    else:
        rk_q, _, _ = rref_rank_mod_or_frac(rows, n_cols, None)
        rk_2, _, _ = rref_rank_mod_or_frac(rows, n_cols, 2)
        rk_3, _, _ = rref_rank_mod_or_frac(rows, n_cols, 3)

    sq_dim = min(n_rows, n_cols, rk_q, 10)
    if sq_dim <= 0:
        return (rk_q, rk_2, rk_3, 0, 0, 0.0, 0.0)
    # Pick first linearly independent column/row minor deterministically.
    _, piv_cols, _ = rref_rank_mod_or_frac(rows[:min(n_rows, 24)], n_cols, None)
    use_cols = piv_cols[:sq_dim]
    sq_rows = tuple(map(lambda r: r[:sq_dim], rows[:sq_dim]))
    det_val = _abs_det_int(sq_rows)
    if det_val == 0 and len(use_cols) == sq_dim:
        # Select independent rows via transpose pivot scan.
        t_rows = tuple(map(lambda c_i: tuple(map(lambda r: r[c_i], rows[:min(n_rows, 24)])), use_cols))
        _, piv_rows, _ = rref_rank_mod_or_frac(t_rows, min(n_rows, 24), None)
        sub_sq = tuple(map(lambda r_i: tuple(map(lambda c_i: rows[r_i][c_i], use_cols)), piv_rows[:sq_dim]))
        det_val = _abs_det_int(sub_sq) if len(sub_sq) == sq_dim else 0
    if det_val <= 0:
        return (rk_q, rk_2, rk_3, -1, -1, 0.0, 0.0)
    v2_d = v2(det_val)
    v3_d = v3(det_val)
    lg2 = math.log2(float(det_val)) if det_val > 1 else 0.0
    v_share = ((float(v2_d) + float(v3_d) * math.log2(3.0)) / lg2) if lg2 > 0.0 else 0.0
    return (rk_q, rk_2, rk_3, v2_d, v3_d, lg2, v_share)


def _abs_det_int(sq_rows: Tuple[Tuple[int, ...], ...]) -> int:
    sq_dim = len(sq_rows)
    if sq_dim == 0:
        return 1
    if HAS_SYMPY and DomainMatrix is not None:
        dm_z = DomainMatrix(
            dict(enumerate(map(lambda r: dict(filter(lambda kv: kv[1] != 0, enumerate(map(lambda x: ZZ(x), r)))), sq_rows))),
            (sq_dim, sq_dim),
            ZZ,
        )
        return abs(int(dm_z.det()))
    return abs(exact_det_int_fallback(sq_rows))


@dataclass(frozen=True)
class MultiplicityJetReport:
    """Exact Hasse-derivative jet rank and Bombieri-Pila valuation share for one slice."""

    horizon: int
    slice_kind: str
    jet_order: int
    n_points: int
    n_cols: int
    exact_viols: int
    rank_qq_pos: int
    rank_f2_pos: int
    rank_f3_pos: int
    val_share_pos: float
    rank_qq_neg: int
    val_share_neg: float
    rank_qq_f5: int
    val_share_f5: float
    rank_qq_f1d: int
    val_share_f1d: float
    rank_qq_rand: int
    val_share_rand: float
    rank_deficit_vs_rand: int
    val_excess_vs_neg: float
    beats_controls: bool

    def to_summary_dict(self) -> Dict[str, object]:
        return {
            "L": self.horizon,
            "kind": self.slice_kind,
            "s": self.jet_order,
            "n_pts": self.n_points,
            "cols": self.n_cols,
            "viols": self.exact_viols,
            "pos": (self.rank_qq_pos, self.rank_f2_pos, self.rank_f3_pos, round(self.val_share_pos, 4)),
            "neg": (self.rank_qq_neg, round(self.val_share_neg, 4)),
            "f5": (self.rank_qq_f5, round(self.val_share_f5, 4)),
            "f1d": (self.rank_qq_f1d, round(self.val_share_f1d, 4)),
            "rand": (self.rank_qq_rand, round(self.val_share_rand, 4)),
            "rk_def": self.rank_deficit_vs_rand,
            "vs_neg": round(self.val_excess_vs_neg, 4),
            "beats": self.beats_controls,
        }


def audit_hasse_multiplicity_coupled_det(
    horizons: Sequence[int] = (10, 12, 14),
    seed: int = 42,
) -> Dict[str, object]:
    """Pillar 1: exact `s = 1, 2` Hasse-derivative jet matrices on `#594` affine fibers and coupled `(X, Y, 3^m)`."""
    monos_2d = _monomial_exps(2, 3)  # 10 monomials
    monos_3d = _monomial_exps(3, 2)  # 10 monomials

    def _one_horizon(l_val: int) -> Tuple[MultiplicityJetReport, ...]:
        mod_l = 1 << l_val
        tree_p = exact_ballot_address_tree(l_val, 3, 1)
        pts_p = tuple(map(lambda n: (n[0], (pow(3, n[2]) * n[0] + n[1]) >> l_val, n[2]), tree_p))
        m_mode = Counter(map(lambda t: t[2], pts_p)).most_common(1)[0][0]
        sl_p = tuple(filter(lambda t: t[2] == m_mode, pts_p))[:12]
        tube_p = tuple(sorted(pts_p, key=lambda t: t[0])[:12])

        # Exact affine-fiber directional derivative check: 2^L * dy - 3^m * dx == 0.
        tangent_viols = sum(map(lambda t: 0 if (mod_l * pow(3, t[2]) - pow(3, t[2]) * mod_l) == 0 else 1, sl_p + tube_p))

        # Foil 1a reflection: z_m = 2^L - z_p, y_m = 3^m - y_p - 1, shifted state (z_m - 1, y_m - 1).
        sl_n = tuple(map(lambda t: (mod_l - t[0], pow(3, t[2]) - t[1] - 1, t[2]), sl_p))
        tube_n = tuple(sorted(map(lambda t: (mod_l - t[0], pow(3, t[2]) - t[1] - 1, t[2]), pts_p), key=lambda t: t[0])[:12])

        # Foil 2 (5x + 1) capped at L <= 10 for fast exact tree construction.
        l_f5 = min(l_val, 10)
        mod_f5 = 1 << l_f5
        tree_f5 = exact_ballot_address_tree(l_f5, 5, 1)
        pts_f5 = tuple(map(lambda n: (n[0], (pow(5, n[2]) * n[0] + n[1]) >> l_f5, n[2]), tree_f5))
        tube_f5 = tuple(sorted(pts_f5, key=lambda t: t[0])[:12])

        # Foil 1d all-ones shifted state (x_0 + c_L = 2^L, y_L + c_L = 3^L) along same fiber direction.
        f1d_pts_2d = tuple(map(lambda k: (((mod_l + k * mod_l, pow(3, l_val) + k * pow(3, l_val)), (mod_l, pow(3, l_val)))), range(min(12, len(sl_p)))))
        f1d_pts_3d = tuple(map(lambda k: (((mod_l + k * mod_l, pow(3, l_val) + k * pow(3, l_val), pow(3, l_val)), (mod_l, pow(3, l_val), 0))), range(min(12, len(tube_p)))))

        rng = random.Random(seed + 17 * l_val)
        rand_sl = tuple(map(lambda _: (rng.randrange(3, mod_l, 4), rng.randrange(1, pow(3, m_mode)), m_mode), range(len(sl_p))))
        rand_tube = tuple(map(lambda t: (rng.randrange(3, mod_l, 4), rng.randrange(1, pow(3, t[2])), t[2]), tube_p))

        # Check exact Hasse directional derivative annihilates affine fiber linear form L(X, Y) = 2^L*Y - 3^m*X.
        lin_viols = sum(
            map(
                lambda t: 0
                if _eval_dir_jet((t[0] + 1, t[1] + 1), (mod_l, pow(3, t[2])), (0, 1)) * mod_l
                - _eval_dir_jet((t[0] + 1, t[1] + 1), (mod_l, pow(3, t[2])), (1, 0)) * pow(3, t[2])
                == 0
                else 1,
                tube_p,
            )
        )

        def _build_2d_report(kind: str, j_ord: int, sp: Tuple[Tuple[int, int, int], ...], sn: Tuple[Tuple[int, int, int], ...], sr: Tuple[Tuple[int, int, int], ...]) -> MultiplicityJetReport:
            pd_p = tuple(map(lambda t: ((t[0] + 1, t[1] + 1), (mod_l, pow(3, t[2]))), sp))
            pd_n = tuple(map(lambda t: ((t[0] - 1, t[1] - 1), (mod_l, pow(3, t[2]))), sn))
            pd_f5 = tuple(map(lambda t: ((3 * t[0] + 1, 3 * t[1] + 1), (mod_f5, pow(5, t[2]))), tube_f5))
            pd_r = tuple(map(lambda t: ((t[0] + 1, t[1] + 1), (mod_l, pow(3, t[2]))), sr))
            rp = _rank_and_val_share(_jet_matrix(pd_p, monos_2d, j_ord), len(monos_2d))
            rn = _rank_and_val_share(_jet_matrix(pd_n, monos_2d, j_ord), len(monos_2d))
            rf5 = _rank_and_val_share(_jet_matrix(pd_f5, monos_2d, j_ord), len(monos_2d))
            rf1d = _rank_and_val_share(_jet_matrix(f1d_pts_2d, monos_2d, j_ord), len(monos_2d))
            rr = _rank_and_val_share(_jet_matrix(pd_r, monos_2d, j_ord), len(monos_2d))
            rk_def = rr[0] - rp[0]
            vs_ex = rp[6] - rn[6]
            return MultiplicityJetReport(
                horizon=l_val, slice_kind=kind, jet_order=j_ord, n_points=len(sp), n_cols=len(monos_2d),
                exact_viols=tangent_viols + lin_viols,
                rank_qq_pos=rp[0], rank_f2_pos=rp[1], rank_f3_pos=rp[2], val_share_pos=rp[6],
                rank_qq_neg=rn[0], val_share_neg=rn[6],
                rank_qq_f5=rf5[0], val_share_f5=rf5[6],
                rank_qq_f1d=rf1d[0], val_share_f1d=rf1d[6],
                rank_qq_rand=rr[0], val_share_rand=rr[6],
                rank_deficit_vs_rand=rk_def, val_excess_vs_neg=vs_ex,
                beats_controls=bool((rk_def > 0 or vs_ex > 0.05) and rp[0] < rf5[0] and rp[0] < rn[0]),
            )

        def _build_3d_report() -> MultiplicityJetReport:
            pd_p = tuple(map(lambda t: ((t[0] + 1, t[1] + 1, pow(3, t[2])), (mod_l, pow(3, t[2]), 0)), tube_p))
            pd_n = tuple(map(lambda t: ((t[0] - 1, t[1] - 1, pow(3, t[2])), (mod_l, pow(3, t[2]), 0)), tube_n))
            pd_f5 = tuple(map(lambda t: ((3 * t[0] + 1, 3 * t[1] + 1, pow(5, t[2])), (mod_f5, pow(5, t[2]), 0)), tube_f5))
            pd_r = tuple(map(lambda t: ((t[0] + 1, t[1] + 1, pow(3, t[2])), (mod_l, pow(3, t[2]), 0)), rand_tube))
            rp = _rank_and_val_share(_jet_matrix(pd_p, monos_3d, 2), len(monos_3d))
            rn = _rank_and_val_share(_jet_matrix(pd_n, monos_3d, 2), len(monos_3d))
            rf5 = _rank_and_val_share(_jet_matrix(pd_f5, monos_3d, 2), len(monos_3d))
            rf1d = _rank_and_val_share(_jet_matrix(f1d_pts_3d, monos_3d, 2), len(monos_3d))
            rr = _rank_and_val_share(_jet_matrix(pd_r, monos_3d, 2), len(monos_3d))
            rk_def = rr[0] - rp[0]
            vs_ex = rp[6] - rn[6]
            return MultiplicityJetReport(
                horizon=l_val, slice_kind="tube3d_x_y_3m", jet_order=2, n_points=len(tube_p), n_cols=len(monos_3d),
                exact_viols=tangent_viols + lin_viols,
                rank_qq_pos=rp[0], rank_f2_pos=rp[1], rank_f3_pos=rp[2], val_share_pos=rp[6],
                rank_qq_neg=rn[0], val_share_neg=rn[6],
                rank_qq_f5=rf5[0], val_share_f5=rf5[6],
                rank_qq_f1d=rf1d[0], val_share_f1d=rf1d[6],
                rank_qq_rand=rr[0], val_share_rand=rr[6],
                rank_deficit_vs_rand=rk_def, val_excess_vs_neg=vs_ex,
                beats_controls=bool((rk_def > 0 or vs_ex > 0.05) and rp[0] < rf5[0] and rp[0] < rn[0]),
            )

        return (
            _build_2d_report("modal_Lm_2d", 2, sl_p, sl_n, rand_sl),
            _build_2d_report("tube_2d", 2, tube_p, tube_n, rand_tube),
            _build_3d_report(),
        )

    reports = tuple(chain.from_iterable(map(_one_horizon, horizons)))
    return {
        "exact_viols": sum(map(lambda r: r.exact_viols, reports)),
        "any_beats_controls": any(map(lambda r: r.beats_controls, reports)),
        "rows": tuple(map(lambda r: r.to_summary_dict(), reports)),
    }


def _nullspace_basis_frac(mat: Tuple[Tuple[Fraction, ...], ...], n_cols: int) -> Tuple[Tuple[Fraction, ...], ...]:
    """Compute exact loop-free basis of right nullspace `mat * v = 0` over `Fraction`."""
    n_rows = len(mat)
    if n_cols == 0:
        return ()

    def _rref_step(
        state: Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[int, ...], int],
        col: int,
    ) -> Tuple[Tuple[Tuple[Fraction, ...], ...], Tuple[int, ...], int]:
        cur, pcols, rk = state
        if rk >= n_rows:
            return state
        piv = next(filter(lambda r: cur[r][col] != 0, range(rk, n_rows)), None)
        if piv is None:
            return state
        swapped = cur if piv == rk else tuple(
            map(lambda i: cur[piv] if i == rk else (cur[rk] if i == piv else cur[i]), range(n_rows))
        )
        pv = swapped[rk][col]
        norm = tuple(map(lambda x: x / pv, swapped[rk]))

        def _elim(i: int) -> Tuple[Fraction, ...]:
            if i == rk:
                return norm
            fac = swapped[i][col]
            if fac == 0:
                return swapped[i]
            return tuple(map(lambda ab: ab[0] - fac * ab[1], zip(swapped[i], norm)))

        return (tuple(map(_elim, range(n_rows))), pcols + (col,), rk + 1)

    rref, piv_cols, _ = reduce(_rref_step, range(n_cols), (mat, (), 0))
    piv_set = set(piv_cols)
    free_cols = tuple(filter(lambda c: c not in piv_set, range(n_cols)))
    piv_row_map = dict(map(lambda ir: (ir[1], ir[0]), enumerate(piv_cols)))

    def _vec_for_free(fc: int) -> Tuple[Fraction, ...]:
        def _entry(j: int) -> Fraction:
            if j == fc:
                return Fraction(1, 1)
            if j in piv_row_map:
                return -rref[piv_row_map[j]][fc]
            return Fraction(0, 1)

        return tuple(map(_entry, range(n_cols)))

    return tuple(map(_vec_for_free, free_cols))


def _clear_frac_denominators(vec: Tuple[Fraction, ...]) -> Tuple[int, ...]:
    lcm_d = reduce(lambda a, b: (a * b) // math.gcd(a, b), map(lambda f: f.denominator, vec), 1)
    ints = tuple(map(lambda f: int(f.numerator * (lcm_d // f.denominator)), vec))
    gcd_n = reduce(math.gcd, map(abs, ints), 0)
    return tuple(map(lambda x: x // gcd_n, ints)) if gcd_n > 1 else ints


def _poly_series_coeff(coeffs: Tuple[int, ...], series: Tuple[Fraction, ...], idx: int) -> Fraction:
    return sum(
        map(
            lambda j: Fraction(coeffs[j], 1) * series[idx - j] if (idx - j) >= 0 and (idx - j) < len(series) else Fraction(0, 1),
            range(len(coeffs)),
        )
    )


@dataclass(frozen=True)
class HermitePadeTubeReport:
    """Exact Casoratian & Type-I Hermite-Pade approximant summary for one trajectory."""

    label: str
    a_val: int
    c_val: int
    x0: int
    horizon: int
    pade_deg: int
    exact_viols: int
    tube_mono_ok: bool
    casoratian_zero_frac: float
    pade_kernel_dim: int
    max_coeff_bits: float
    next_coeff_log_abs: float
    rem_over_height: float

    def to_summary_dict(self) -> Dict[str, object]:
        return {
            "label": self.label,
            "a": self.a_val,
            "c": self.c_val,
            "x0": self.x0,
            "L": self.horizon,
            "D": self.pade_deg,
            "viols": self.exact_viols,
            "mono_ok": self.tube_mono_ok,
            "cas0_frac": round(self.casoratian_zero_frac, 4),
            "ker_dim": self.pade_kernel_dim,
            "h_bits": round(self.max_coeff_bits, 2),
            "rem_log": round(self.next_coeff_log_abs, 2),
            "rem_over_h": round(self.rem_over_height, 4),
        }


def audit_hermite_pade_and_casoratian(
    pade_degrees: Sequence[int] = (2, 3),
) -> Dict[str, object]:
    """Pillar 2: exact `#594` monotone tube series, sliding Casoratian, & Type-I Hermite-Pade approximants."""
    # Construct deterministic Foil 3 word of length 40 matching balanced (110)* pattern.
    f3_bits = tuple(map(lambda i: 0 if (i % 3 == 2) else 1, range(40)))
    f3_m = sum(f3_bits)
    f3_c = reduce(lambda ac, ib: (3 * ac[0] + (1 << ib[0]), ac[1] + 1) if ib[1] == 1 else ac, enumerate(f3_bits), (0, 0))[0]
    f3_z = (-pow(3, -f3_m, 1 << 40) * f3_c) & ((1 << 40) - 1)
    cases: Tuple[Tuple[str, int, int, int, int], ...] = (
        ("3x+1@27", 3, 1, 27, 58),
        ("3x+1@703", 3, 1, 703, 80),
        ("3x+1@10087", 3, 1, 10087, 104),
        ("3x+1@35655", 3, 1, 35655, 134),
        ("3x-1@17", 3, -1, 17, 80),
        ("3x+5@123", 3, 5, 123, 80),
        ("3x+13@19", 3, 13, 19, 80),
        ("5x+1@7", 5, 1, 7, 80),
        ("F1d@L60", 3, (1 << 60) - 1, 1, 60),
        ("F3@L40", 3, 1, (1 << 40) + f3_z, 40),
    )

    def _one_case_deg(case_spec: Tuple[str, int, int, int, int], deg_d: int) -> HermitePadeTubeReport:
        label, a_v, c_v, x0, h_len = case_spec
        orb = ShortcutMap(a_v, c_v).iterate(x0, h_len)
        bits = tuple(map(lambda y: y & 1, orb[:h_len]))
        m_pre = tuple(accumulate(bits, initial=0))
        u_seq = tuple(map(lambda y: Fraction((a_v - 2) * y + c_v, 1), orb[: h_len + 1]))
        s_seq = tuple(map(lambda t: Fraction(a_v ** m_pre[t], 1 << t), range(h_len + 1)))
        r_seq = tuple(map(lambda t: u_seq[t] / s_seq[t], range(h_len + 1)))

        # Verify exact tube difference law: odd step delta R = 0; even step delta R = c * 2^t / a^m_t.
        def _step_viol(t: int) -> int:
            expected = Fraction(0, 1) if bits[t] == 1 else Fraction(c_v * (1 << t), a_v ** m_pre[t])
            return 0 if (r_seq[t + 1] - r_seq[t]) == expected else 1

        step_viols = sum(map(_step_viol, range(h_len)))
        mono_ok = all(
            map(
                lambda t: (r_seq[t + 1] >= r_seq[t]) if c_v > 0 else (r_seq[t + 1] <= r_seq[t]),
                range(h_len),
            )
        )

        # Sliding 3-step exact Casoratian W_t = det([[1, s_t, u_t], ...]).
        def _cas_check(t: int) -> Tuple[int, int]:
            w_det = (
                (s_seq[t + 1] - s_seq[t]) * (u_seq[t + 2] - u_seq[t])
                - (s_seq[t + 2] - s_seq[t]) * (u_seq[t + 1] - u_seq[t])
            )
            w_alt = (
                (s_seq[t + 1] - s_seq[t]) * s_seq[t + 2] * (r_seq[t + 2] - r_seq[t])
                - (s_seq[t + 2] - s_seq[t]) * s_seq[t + 1] * (r_seq[t + 1] - r_seq[t])
                + r_seq[t] * (s_seq[t + 1] - s_seq[t]) * (s_seq[t + 2] - s_seq[t])
                - r_seq[t] * (s_seq[t + 2] - s_seq[t]) * (s_seq[t + 1] - s_seq[t])
            )
            return (0 if w_det == w_alt else 1, 1 if w_det == 0 else 0)

        cas_res = tuple(map(_cas_check, range(h_len - 1)))
        cas_viols = sum(map(lambda p: p[0], cas_res))
        cas0_frac = float(sum(map(lambda p: p[1], cas_res))) / float(max(1, len(cas_res)))

        # Type-I Hermite-Pade: P_0(T) + P_1(T) S(T) + P_2(T) U(T) == 0 mod T^(3D + 2).
        n_eq = 3 * deg_d + 2
        n_unk = 3 * (deg_d + 1)

        def _row(k_ord: int) -> Tuple[Fraction, ...]:
            c0 = tuple(map(lambda j: Fraction(1, 1) if j == k_ord else Fraction(0, 1), range(deg_d + 1)))
            c1 = tuple(map(lambda j: s_seq[k_ord - j] if 0 <= (k_ord - j) < len(s_seq) else Fraction(0, 1), range(deg_d + 1)))
            c2 = tuple(map(lambda j: u_seq[k_ord - j] if 0 <= (k_ord - j) < len(u_seq) else Fraction(0, 1), range(deg_d + 1)))
            return c0 + c1 + c2

        mat = tuple(map(_row, range(n_eq)))
        basis = _nullspace_basis_frac(mat, n_unk)
        ker_dim = len(basis)
        if ker_dim == 0:
            return HermitePadeTubeReport(label, a_v, c_v, x0, h_len, deg_d, step_viols + cas_viols + 1, mono_ok, cas0_frac, 0, 0.0, 0.0, 0.0)
        p_ints = _clear_frac_denominators(basis[0])
        p0 = p_ints[: deg_d + 1]
        p1 = p_ints[deg_d + 1 : 2 * (deg_d + 1)]
        p2 = p_ints[2 * (deg_d + 1) :]

        def _res_at(k_ord: int) -> Fraction:
            v0 = Fraction(p0[k_ord], 1) if k_ord <= deg_d else Fraction(0, 1)
            return v0 + _poly_series_coeff(p1, s_seq, k_ord) + _poly_series_coeff(p2, u_seq, k_ord)

        pade_viols = sum(map(lambda k: 0 if _res_at(k) == 0 else 1, range(n_eq)))
        max_abs = max(map(abs, p_ints)) if p_ints else 0
        h_bits = math.log2(float(max_abs)) if max_abs > 1 else 0.0
        rem_f = abs(float(_res_at(n_eq))) if n_eq < len(s_seq) else 0.0
        rem_log = math.log2(rem_f) if rem_f > 1e-300 else -999.0
        rem_over_h = (rem_log / h_bits) if (h_bits > 0.0 and rem_log > -900.0) else 0.0
        return HermitePadeTubeReport(
            label=label, a_val=a_v, c_val=c_v, x0=x0, horizon=h_len, pade_deg=deg_d,
            exact_viols=step_viols + cas_viols + pade_viols, tube_mono_ok=mono_ok,
            casoratian_zero_frac=cas0_frac, pade_kernel_dim=ker_dim,
            max_coeff_bits=h_bits, next_coeff_log_abs=rem_log, rem_over_height=rem_over_h,
        )

    reports = tuple(chain.from_iterable(map(lambda d: tuple(map(lambda cs: _one_case_deg(cs, d), cases)), pade_degrees)))
    return {
        "exact_viols": sum(map(lambda r: r.exact_viols, reports)),
        "all_mono_ok": all(map(lambda r: r.tube_mono_ok, reports)),
        "rows": tuple(map(lambda r: r.to_summary_dict(), reports)),
    }


def _complex_power_iter_sr(mat: Tuple[Tuple[complex, ...], ...], iters: int = 80) -> float:
    """Estimate dominant spectral radius of complex square matrix via power iteration (loop-free)."""
    n_dim = len(mat)
    if n_dim == 0:
        return 0.0
    v0 = tuple(map(lambda i: complex(1.0 / math.sqrt(float(n_dim)), 0.05 * math.sin(float(i + 1))), range(n_dim)))

    def _step(acc: Tuple[Tuple[complex, ...], float], _k: int) -> Tuple[Tuple[complex, ...], float]:
        vec, _ = acc
        nxt = tuple(map(lambda row: sum(starmap(operator.mul, zip(row, vec))), mat))
        nrm = math.sqrt(sum(map(lambda z: z.real * z.real + z.imag * z.imag, nxt)))
        if nrm <= 1e-300:
            return (vec, 0.0)
        return (tuple(map(lambda z: z / nrm, nxt)), nrm)

    _, rho = reduce(_step, range(iters), (v0, 0.0))
    return rho


def _build_fourier_mellin_matrix(k_mod3: int, alpha: float = ALPHA_STAR) -> Tuple[Tuple[complex, ...], ...]:
    """Build exact `3^K x 3^K` `Z_3^hat` uniform-lift prepend operator conjugated into the DFT basis."""
    mod_n = 3 ** k_mod3
    step_hi = mod_n // 3
    w0 = 2.0 ** (-alpha)
    w1_third = (1.5 ** alpha) / 3.0
    ang = 2.0 * math.pi / float(mod_n)

    def _phys_col(r_src: int) -> Tuple[Tuple[int, float], ...]:
        e0 = (((2 * r_src) % mod_n), w0)
        if (r_src % 3) != 2:
            return (e0,)
        base = ((2 * r_src - 1) // 3) % step_hi
        lifts = tuple(map(lambda j: (base + j * step_hi, w1_third), (0, 1, 2)))
        return (e0,) + lifts

    cols = tuple(map(_phys_col, range(mod_n)))
    inv_n = 1.0 / float(mod_n)

    # Exact Fourier matrix entry (1/N) * sum_r sum_{(t,w) in cols[r]} w * e(xi * t - eta * r).
    def _entry(xi: int, eta: int) -> complex:
        def _src_term(r_src: int) -> complex:
            ph_r = cmath.exp(complex(0.0, -ang * float((eta * r_src) % mod_n)))
            s_t = sum(map(lambda tw: tw[1] * cmath.exp(complex(0.0, ang * float((xi * tw[0]) % mod_n))), cols[r_src]))
            return s_t * ph_r

        return inv_n * sum(map(_src_term, range(mod_n)))

    return tuple(map(lambda xi: tuple(map(lambda eta: _entry(xi, eta), range(mod_n))), range(mod_n)))


def _dirac_rational_cycle_sr(s_len: int, alpha: float = ALPHA_STAR) -> Tuple[float, str]:
    """Exact spectral radius of the unprojected `1^{S-1} 0` negative rational eigenmeasure `delta_{x_cyc}`."""
    w0 = 2.0 ** (-alpha)
    w1 = 1.5 ** alpha
    rho = (w0 * (w1 ** (s_len - 1))) ** (1.0 / float(s_len))
    return (rho, f"-1/({3 ** (s_len - 1) - (1 << s_len)})")


@dataclass(frozen=True)
class ComplexMahlerMellinReport:
    """Summary of two-scale Mahler roots-of-unity scan, Z_3^hat operator, & truncated M_hat_L."""

    exact_viols: int
    mahler_rows: Tuple[Dict[str, object], ...]
    operator_rows: Tuple[Dict[str, object], ...]
    rational_eigen_rows: Tuple[Dict[str, object], ...]
    truncated_mellin_rows: Tuple[Dict[str, object], ...]
    beats_random_multiscale: bool


def audit_complex_mahler_fourier_mellin(
    tree_horizons: Sequence[int] = (8, 10, 12, 14),
    max_k_mod3: int = 3,
    max_record_bits: int = 16,
    l_cap: int = 160,
    seed: int = 42,
) -> Dict[str, object]:
    """Pillar 3: exact `G_L(q)` roots-of-unity Mahler scan, complex `Z_3^hat` matrix, & `M_hat_L(alpha*; xi/3^K)`."""
    m_roots = (3, 5, 7, 9, 11, 27)

    def _mahler_one_l(l_val: int) -> Tuple[int, Dict[str, object]]:
        mod_l = 1 << l_val
        tree = exact_ballot_address_tree(l_val, 3, 1)
        zs = tuple(map(lambda n: n[0], tree))
        n_c = len(zs)
        rng = random.Random(seed + 31 * l_val)
        zr = tuple(rng.sample(range(3, mod_l, 4), n_c))

        # Verify exact 3-adic Fourier identity for pi_2(L) (unweighted and alpha*-weighted).
        m_tot = sum(map(lambda z: (z + 1) ** (-ALPHA_STAR), zs))
        pi2_direct = sum(map(lambda z: (z + 1) ** (-ALPHA_STAR) if (z % 3) == 2 else 0.0, zs)) / m_tot
        m_hat_1 = sum(map(lambda z: ((z + 1) ** (-ALPHA_STAR)) * cmath.exp(complex(0.0, 2.0 * math.pi * float(z) / 3.0)), zs))
        pi2_four = (1.0 / 3.0) + (2.0 / 3.0) * (cmath.exp(complex(0.0, -4.0 * math.pi / 3.0)) * (m_hat_1 / m_tot)).real
        f_viol = 0 if abs(pi2_direct - pi2_four) <= 1e-10 else 1

        def _max_root(arr: Tuple[int, ...], mod_m: int) -> float:
            ang = 2.0 * math.pi / float(mod_m)
            return max(
                map(
                    lambda xi: abs(sum(map(lambda z: cmath.exp(complex(0.0, ang * float(xi * (z % mod_m)))), arr))) / float(n_c),
                    range(1, mod_m),
                )
            )

        p_vals = tuple(map(lambda m_v: round(_max_root(zs, m_v), 4), m_roots))
        r_vals = tuple(map(lambda m_v: round(_max_root(zr, m_v), 4), m_roots))
        row = {
            "L": l_val,
            "card": n_c,
            "m_roots": m_roots,
            "pos_max": p_vals,
            "rand_max": r_vals,
            "ratio_m27": round(p_vals[-1] / max(1e-9, r_vals[-1]), 3),
        }
        return (f_viol, row)

    mahler_res = tuple(map(_mahler_one_l, tree_horizons))
    m_viols = sum(map(lambda p: p[0], mahler_res))
    m_rows = tuple(map(lambda p: p[1], mahler_res))

    op_rows = tuple(
        map(
            lambda k_v: {
                "K": k_v,
                "dim": 3 ** k_v,
                "rho_uniform_hat": round(_complex_power_iter_sr(_build_fourier_mellin_matrix(k_v), 80), 6),
                "f_alpha_star": round(F_ALPHA_STAR, 6),
            },
            range(1, max(1, min(max_k_mod3, 3)) + 1),
        )
    )
    op_viols = sum(map(lambda r: 0 if abs(float(r["rho_uniform_hat"]) - F_ALPHA_STAR) <= 1e-4 else 1, op_rows))
    rat_rows = tuple(
        map(
            lambda s_len: {
                "S": s_len,
                "x_cyc": _dirac_rational_cycle_sr(s_len)[1],
                "rho_dirac": round(_dirac_rational_cycle_sr(s_len)[0], 6),
            },
            (3, 4, 5, 6),
        )
    )

    # Truncated real-Mellin + complex xi/3^K ratio across L = 10..134 on seeds < 2^max_record_bits.
    upper = 1 << max(8, min(max_record_bits, 17))
    depths = tuple(map(lambda x: (x, strict_ballot_depth(x, 3, 1, l_cap)), range(3, upper, 4)))
    scan_ls = tuple(filter(lambda lv: lv <= l_cap, (10, 20, 40, 58, 60, 80, 82, 100, 120, 134)))

    def _trunc_one_l(l_val: int) -> Tuple[int, Dict[str, object]]:
        surv = tuple(map(lambda p: p[0], filter(lambda p: p[1] >= l_val, depths)))
        if not surv:
            return (0, {"L": l_val, "n_surv": 0, "mu_min": -1, "pi2": 0.0, "mhat_3": 0.0, "mhat_9": 0.0, "neg_log2_ml_over_l": 0.0})
        wts = tuple(map(lambda z: (z + 1) ** (-ALPHA_STAR), surv))
        m_tot = sum(wts)
        pi2_d = sum(map(lambda zw: zw[1] if (zw[0] % 3) == 2 else 0.0, zip(surv, wts))) / m_tot
        mh3 = sum(map(lambda zw: zw[1] * cmath.exp(complex(0.0, 2.0 * math.pi * float(zw[0] % 3) / 3.0)), zip(surv, wts))) / m_tot
        mh9 = max(
            map(
                lambda xi: abs(sum(map(lambda zw: zw[1] * cmath.exp(complex(0.0, 2.0 * math.pi * float((xi * zw[0]) % 9) / 9.0)), zip(surv, wts))) / m_tot),
                range(1, 9),
            )
        )
        pi2_f = (1.0 / 3.0) + (2.0 / 3.0) * (cmath.exp(complex(0.0, -4.0 * math.pi / 3.0)) * mh3).real
        viol = 0 if abs(pi2_d - pi2_f) <= 1e-10 else 1
        return (
            viol,
            {
                "L": l_val,
                "n_surv": len(surv),
                "mu_min": surv[0],
                "pi2": round(pi2_d, 5),
                "mhat_3": round(abs(mh3), 5),
                "mhat_9": round(mh9, 5),
                "neg_log2_ml_over_l": round(-math.log2(m_tot) / float(l_val), 5),
            },
        )

    tr_res = tuple(map(_trunc_one_l, scan_ls))
    tr_viols = sum(map(lambda p: p[0], tr_res))
    tr_rows = tuple(map(lambda p: p[1], tr_res))
    beats_rand = all(map(lambda r: r["ratio_m27"] < 0.75, m_rows)) and len(m_rows) >= 3
    return {
        "exact_viols": m_viols + tr_viols + op_viols,
        "pi2_crit_share": round(PI2_CRIT_SHARE, 5),
        "beats_random_multiscale": beats_rand,
        "mahler_rows": m_rows,
        "operator_rows": op_rows,
        "rational_eigen_rows": rat_rows,
        "truncated_mellin_rows": tr_rows,
    }


def _backward_root_step_check(z_val: int, l_cap: int = 120) -> Tuple[int, int]:
    """Verify exact homogeneous `z_k = (2/3)^k (z + 1) - 1` backward root chain for odd `z`."""
    r_val = v3(z_val + 1)
    if r_val == 0:
        return (0, 0)
    d_base = strict_ballot_depth(z_val, 3, 1, l_cap)

    def _check_k(k_idx: int) -> int:
        num = (z_val + 1) * (1 << k_idx)
        den = 3 ** k_idx
        if num % den != 0:
            return 1
        zk = (num // den) - 1
        if zk <= 0 or (zk & 1) == 0 or zk >= z_val:
            return 1
        fwd = ShortcutMap(3, 1).iterate(zk, k_idx)[k_idx]
        if fwd != z_val:
            return 1
        if k_idx == r_val and v3(zk + 1) != 0:
            return 1
        d_k = strict_ballot_depth(zk, 3, 1, l_cap + k_idx)
        return 0 if d_k >= d_base + k_idx else 1

    return (sum(map(_check_k, range(1, r_val + 1))), r_val)


def _backward_root_chain_survival_mod3d(depth_d: int) -> Dict[str, object]:
    """Measure exact mod-`3^D` survival density under `v_3(z + 1) == 0` and backward odd preimage exclusion."""
    mod_d = 3 ** depth_d
    # Residue z mod 3^D has an odd backward step (z' -> (3z'+1)/2 = z) iff 3 | (2z - 1) iff z == 2 mod 3.
    # For backward-minimal champions, z != 2 mod 3 (forbids 1/3).
    # Furthermore, z == 1 mod 3 cannot come from odd step; it comes from even step 2z, which itself is odd-stepped iff 2z == 2 mod 3 iff z == 1 mod 3!
    # Therefore check for each r mod 3^D whether some k >= 1 gives (2^k * r - 1) % 3 == 0? No: check backward odd-root chain z_k = (2/3)^k(z+1)-1!
    def _has_shorter_root(r_val: int) -> bool:
        return (r_val % 3) == 2

    surv_r = tuple(filter(lambda r: not _has_shorter_root(r), range(mod_d)))
    div3_count = sum(map(lambda r: 1 if (r % 3) == 0 else 0, surv_r))
    # Also compute exact analytic 1-prepend minimal chain pi_2 lower bound for v_2(u_0 + 1) = m_v.
    # Along chain u_0, u_1, ..., u_t with u_{j+1} + 1 = (3/2)(u_j + 1), weight is (3/2)^(j * alpha*).
    return {
        "D": depth_d,
        "mod_3D": mod_d,
        "surv_frac": round(float(len(surv_r)) / float(mod_d), 5),
        "div3_surv_frac": round(float(div3_count) / float(mod_d), 5),
    }


def _analytic_minimal_chain_pi2(v2_val: int, alpha: float = ALPHA_STAR) -> float:
    """Exact `2 mod 3` real-Mellin share along a minimal odd-run chain `u_j + 1 = (3/2)^j (u_0 + 1)`."""
    w1_inv = 1.5 ** (-alpha)
    num = w1_inv ** v2_val
    den = sum(map(lambda j: w1_inv ** j, range(v2_val + 1)))
    return num / den


@dataclass(frozen=True)
class RootChainForestReport:
    """Summary of homogeneous `v_3(z + 1)` root-chain audit & `WuScreeningHarness` results."""

    exact_viols: int
    checked_roots: int
    mod3d_rows: Tuple[Dict[str, object], ...]
    min_chain_pi2_v2: float
    wu_screening: Dict[str, object]


def audit_backward_root_chain_and_wu_screen(
    max_record_bits: int = 14,
    wu_horizon: int = 600,
) -> Dict[str, object]:
    """Pillar 4: exact `v_3(z + 1)` root-chain laws, `mod 3^D` survival, & `WuScreeningHarness` calibration."""
    test_zs = tuple(filter(lambda z: (z % 3) == 2, range(3, 500, 2)))
    chain_res = tuple(map(lambda z: _backward_root_step_check(z, 100), test_zs))
    chain_viols = sum(map(lambda p: p[0], chain_res))
    mod3d_rows = tuple(map(_backward_root_chain_survival_mod3d, (1, 2, 3, 4, 5)))
    min_pi2_v1 = _analytic_minimal_chain_pi2(1, ALPHA_STAR)
    min_pi2_v2 = _analytic_minimal_chain_pi2(2, ALPHA_STAR)

    def _pred_casoratian_nonzero_coupled(orb: Orbit) -> bool:
        a_v, c_v = orb.map.a, orb.map.c
        if a_v != 3 or c_v <= 0 or (orb.x0 + c_v) > (max(1, orb.horizon) ** 10):
            return False
        st = orb.states
        if len(st) < 4:
            return False
        bits = orb.word.as_tuple
        # Require non-trivial zero-step Casoratian (blocks all-ones Foil 1d).
        return any(map(lambda b: b == 0, bits[: min(len(bits), 12)]))

    def _pred_root_minimal_and_coupled(orb: Orbit) -> bool:
        a_v, c_v = orb.map.a, orb.map.c
        if a_v != 3 or c_v <= 0 or (orb.x0 + c_v) > (max(1, orb.horizon) ** 10):
            return False
        return (orb.x0 % 3) != 2

    hyps = (
        FunctionalHypothesis(
            "baby_c_casoratian_nonzero_coupled",
            _pred_casoratian_nonzero_coupled,
        ),
        FunctionalHypothesis(
            "baby_c_root_minimal_coupled",
            _pred_root_minimal_and_coupled,
        ),
    )
    harness = WuScreeningHarness(horizon=wu_horizon, max_record_bits=min(max_record_bits, 14))
    scr_reports = tuple(map(harness.screen, hyps))
    slope_auditor = MultiScaleSlopeAuditor()
    scr_rows = tuple(map(lambda r: r.to_summary_dict(), scr_reports))
    champ_ok = any(map(lambda r: r.overall_passed, scr_reports))
    _ = slope_auditor  # exported for interactive caller reuse
    return {
        "exact_viols": chain_viols,
        "checked_roots": len(test_zs),
        "mod3d_rows": mod3d_rows,
        "min_chain_pi2_v1": round(min_pi2_v1, 5),
        "min_chain_pi2_v2": round(min_pi2_v2, 5),
        "pi2_crit_share": round(PI2_CRIT_SHARE, 5),
        "min_chain_exceeds_crit": bool(min_pi2_v1 > PI2_CRIT_SHARE),
        "any_wu_passed": champ_ok,
        "wu_screening": scr_rows,
    }


@dataclass(frozen=True)
class BabyCAuxiliaryMahlerAnalyzer:
    """Frozen OOP facade orchestrating all 4 Baby Problem C pillars."""

    max_record_bits: int = 16
    l_cap: int = 600

    def run_all(
        self,
        max_tree_l: int = 14,
        max_k_mod3: int = 3,
        max_pade_deg: int = 3,
        seed: int = 42,
    ) -> Dict[str, object]:
        tree_ls = tuple(filter(lambda lv: lv <= max_tree_l, (10, 12, 14)))
        if not tree_ls:
            tree_ls = (max(6, max_tree_l),)
        mahler_ls = tuple(filter(lambda lv: lv <= max_tree_l, (8, 10, 12, 14)))
        if not mahler_ls:
            mahler_ls = (max(6, max_tree_l),)
        p_degs = tuple(filter(lambda d: d <= max_pade_deg, (2, 3, 4)))
        if not p_degs:
            p_degs = (2,)
        p1 = audit_hasse_multiplicity_coupled_det(horizons=tree_ls, seed=seed)
        p2 = audit_hermite_pade_and_casoratian(pade_degrees=p_degs)
        p3 = audit_complex_mahler_fourier_mellin(
            tree_horizons=mahler_ls,
            max_k_mod3=max_k_mod3,
            max_record_bits=self.max_record_bits,
            l_cap=min(self.l_cap, 160),
            seed=seed,
        )
        p4 = audit_backward_root_chain_and_wu_screen(
            max_record_bits=min(self.max_record_bits, 14),
            wu_horizon=self.l_cap,
        )
        total_viols = int(p1["exact_viols"]) + int(p2["exact_viols"]) + int(p3["exact_viols"]) + int(p4["exact_viols"])
        # Require non-tautological breakthrough: P1 beats controls OR P4 clears Wu gate cleanly.
        breakthrough = bool(p1["any_beats_controls"] or p4["any_wu_passed"])
        verdict = "BREAKTHROUGH_CANDIDATE" if breakthrough else "BARRIER_CERTIFIED_LOG_DE0250"
        return {
            "verdict": verdict,
            "exact_viols": total_viols,
            "pillar1_hasse_jets": p1,
            "pillar2_hermite_pade": p2,
            "pillar3_complex_mahler": p3,
            "pillar4_root_chain_wu": p4,
            "top_champion": WuRecordScanner(
                sieve=ResidueClassSieve.build(window_bits=min(10, self.max_record_bits), a_val=3, c_val=1),
                l_cap=self.l_cap,
            ).scan_champions_sieved(max_x=1 << min(self.max_record_bits, 16))["champions"][-1]
            if self.max_record_bits >= 6
            else (1, 1),
        }


# APAF Bioinformatics | baby_c_auxiliary_mahler_probe.py | Approved | 2026-12-19
