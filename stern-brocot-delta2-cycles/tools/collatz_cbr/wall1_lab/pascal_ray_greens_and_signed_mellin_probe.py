"""Reusable Round-6 probe: exact 1D Pascal-triangle Negative-Binomial `a * 3^v` ray Green's
function, mod-3 sibling-difference trichotomy, zero-wrap weighted Mellin Parseval law,
bilinear sub-shell projection, `3`-adic run-pair log-cumulant, & multi-split MITM syzygy."""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain
import math
from typing import Dict, List, Sequence, Tuple

from .fourier_2adic import dlog_shell_reps, exact_mu_table, hamming_slice_table, radix2_fft
from .grid2d import LOG2_DIV_LOG3, signed_mod, v2, v3
from .models import Orbit, ShortcutMap
from .post598_algebra_primitives import (
    default_champion_foil_specs,
    extract_general_run_pairs as _extract_general_run_pairs,
)
from .wu_hypothesis_harness import FunctionalHypothesis, WuScreeningHarness


def _e2pow(b_len: int, n_val: int) -> complex:
    mod_b = 1 << b_len
    return cmath.exp(2j * math.pi * float(n_val & (mod_b - 1)) / float(mod_b))


def _ray_green_table(
    p_val: float, a_val: int, max_b: int, max_v: int,
) -> Tuple[Dict[Tuple[int, int, int], complex], Dict[Tuple[int, int], complex]]:
    """Build exact unrolled `(ray_kernel[b, v, t], ray_tail[b, v])` via loop-free DP."""
    q0_val = 1.0 - p_val

    def _step_b(
        acc: Tuple[Dict[Tuple[int, int, int], complex], Dict[Tuple[int, int], complex]], b_cur: int,
    ) -> Tuple[Dict[Tuple[int, int, int], complex], Dict[Tuple[int, int], complex]]:
        ker, tail = acc
        ker[(b_cur, 0, 0)] = 1.0 + 0.0j
        tail[(b_cur, 0)] = 0.0 + 0.0j

        def _upd_v(
            st: Tuple[Dict[Tuple[int, int, int], complex], Dict[Tuple[int, int], complex]], v_cur: int,
        ) -> Tuple[Dict[Tuple[int, int, int], complex], Dict[Tuple[int, int], complex]]:
            k_d, t_d = st
            ph = _e2pow(b_cur, a_val * (3 ** (v_cur - 1))).conjugate()
            t_d[(b_cur, v_cur)] = q0_val * t_d[(b_cur - 1, v_cur)] + p_val * ph * t_d[(b_cur - 1, v_cur - 1)]
            k_d.update(
                map(
                    lambda t_i: (
                        (b_cur, v_cur, t_i),
                        q0_val * k_d.get((b_cur - 1, v_cur, t_i - 1), 0.0j)
                        + p_val * ph * k_d.get((b_cur - 1, v_cur - 1, t_i - 1), 0.0j),
                    ),
                    range(v_cur, b_cur + 1),
                )
            )
            return (k_d, t_d)

        return reduce(_upd_v, range(1, max_v + 1), (ker, tail))

    init_tail: Dict[Tuple[int, int], complex] = {(0, 0): 0.0 + 0.0j}
    init_tail.update(map(lambda v_i: ((0, v_i), 1.0 + 0.0j), range(1, max_v + 1)))
    return reduce(_step_b, range(1, max_b + 1), ({(0, 0, 0): 1.0 + 0.0j}, init_tail))


def _binom_diff_coeff(p_val: float, d_pow: int, h_lag: int) -> float:
    rho = (p_val * p_val) + ((1.0 - p_val) ** 2)
    w0, w1 = ((1.0 - p_val) ** 2) / rho, (p_val * p_val) / rho
    return sum(
        map(
            lambda a_i: float(math.comb(d_pow, a_i) * math.comb(d_pow, a_i + h_lag))
            * (w1 ** (2 * a_i + h_lag)) * (w0 ** (2 * d_pow - 2 * a_i - h_lag)),
            range(d_pow + 1 - h_lag),
        )
    )


def _short_char_sum(k_win: int, l_bits: int, u_val: int) -> complex:
    _reps, dlog = dlog_shell_reps(l_bits + 2)
    mask_l = (1 << l_bits) - 1
    ang = 2j * math.pi / float(1 << l_bits)
    return sum(
        map(
            lambda j: cmath.exp(ang * float((u_val * (dlog[2 * j + 1] & mask_l)) & mask_l)),
            range(1 << (k_win - 1)),
        )
    )


def _mellin_lambda(p_val: float, l_bits: int, u_val: int) -> complex:
    return 2.0 * ((1.0 - p_val) ** 2) + 2.0 * (p_val * p_val) * _e2pow(l_bits, u_val)


def _gauss_elim_frac(
    rows: Sequence[Sequence[Fraction]],
) -> Tuple[int, Fraction]:
    """Single loop-free Fraction Gaussian elimination returning `(rank, det)`."""
    n_rows = len(rows)
    if n_rows == 0:
        return (0, Fraction(1))
    n_cols = len(rows[0])

    def _elim(
        state: Tuple[Tuple[Tuple[Fraction, ...], ...], int, Fraction], col: int,
    ) -> Tuple[Tuple[Tuple[Fraction, ...], ...], int, Fraction]:
        mat, piv_r, det_a = state
        cand = next(filter(lambda r_i: r_i >= piv_r and mat[r_i][col] != 0, range(piv_r, n_rows)), None)
        if cand is None:
            return (mat, piv_r, Fraction(0))
        rows_l = list(mat)
        sgn = Fraction(1)
        if cand != piv_r:
            rows_l[piv_r], rows_l[cand] = rows_l[cand], rows_l[piv_r]
            sgn = Fraction(-1)
        piv, pv = rows_l[piv_r], rows_l[piv_r][col]
        new_m = tuple(
            map(
                lambda r_i: rows_l[r_i]
                if (r_i <= piv_r or rows_l[r_i][col] == 0)
                else tuple(map(lambda j: rows_l[r_i][j] - (rows_l[r_i][col] / pv) * piv[j], range(n_cols))),
                range(n_rows),
            )
        )
        return (new_m, piv_r + 1, det_a * sgn * pv)

    _fin, rk, det_f = reduce(_elim, range(min(n_rows, n_cols)), (tuple(map(tuple, rows)), 0, Fraction(1)))
    return (rk, det_f if n_rows == n_cols else Fraction(0))


def _mat_rank_det_int(mat: Sequence[Sequence[int]]) -> Tuple[int, int]:
    rk, det_f = _gauss_elim_frac(tuple(map(lambda r: tuple(map(Fraction, r)), mat)))
    return (rk, int(det_f.numerator // det_f.denominator))


def _sylvester_matrix(p_c: Sequence[int], q_c: Sequence[int]) -> Tuple[Tuple[int, ...], ...]:
    dp, dq = len(p_c) - 1, len(q_c) - 1
    sz = dp + dq
    return tuple(map(lambda i: (0,) * i + tuple(p_c) + (0,) * (sz - len(p_c) - i), range(dq))) + tuple(
        map(lambda i: (0,) * i + tuple(q_c) + (0,) * (sz - len(q_c) - i), range(dp))
    )


def _word_c_and_m(bits: Sequence[int]) -> Tuple[int, int]:
    return reduce(
        lambda acc, item: (3 * acc[0] + (1 << item[0]), acc[1] + 1) if item[1] == 1 else acc,
        enumerate(bits),
        (0, 0),
    )


def _padic_log3_series(x_num: int, x_den: int, prec_k: int) -> int:
    mod3 = 3 ** prec_k
    t_val = (((x_num - x_den) % mod3) * pow(x_den % mod3, -1, mod3)) % mod3
    if t_val % 3 != 0:
        return 0

    def _term(n_i: int) -> int:
        p3 = v3(n_i)
        pow_t = pow(t_val, n_i, 3 ** (prec_k + p3))
        if pow_t % (3 ** p3) != 0:
            return 0
        sgn = 1 if (n_i % 2 == 1) else -1
        return (sgn * ((pow_t // (3 ** p3)) % mod3) * pow((n_i // (3 ** p3)) % mod3, -1, mod3)) % mod3

    return sum(map(_term, range(1, prec_k + 5))) % mod3


def _corr_pair(xs: Sequence[float], ys: Sequence[float]) -> float:
    n = len(xs)
    if n < 3:
        return 0.0
    mx, my = sum(xs) / float(n), sum(ys) / float(n)
    num = sum(map(lambda p: (p[0] - mx) * (p[1] - my), zip(xs, ys)))
    den = math.sqrt(sum(map(lambda x: (x - mx) ** 2, xs)) * sum(map(lambda y: (y - my) ** 2, ys)))
    return (num / den) if den > 1e-12 else 0.0


def _benchmark_specs() -> Tuple[Tuple[str, int, int, int, int], ...]:
    return default_champion_foil_specs(cap_270271_horizon=140, foil_horizon=60)


def _dict_fields(obj: object, keys: Sequence[str]) -> Dict[str, object]:
    return dict(map(lambda k: (k, getattr(obj, k)), keys))


@dataclass(frozen=True)
class PascalRayGreensReport:
    exact_viols: int
    mu_ray_viols: int
    slice_ray_viols: int
    green_recon_max_err: float
    phase_defect_viols: int
    conserv_max_err: float
    jensen_viols: int
    sibling_mod3_viols: int
    ray_rows: Tuple[Dict[str, object], ...]
    anatomy_rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return _dict_fields(self, (
            "exact_viols", "mu_ray_viols", "slice_ray_viols", "green_recon_max_err",
            "phase_defect_viols", "conserv_max_err", "jensen_viols", "sibling_mod3_viols",
            "ray_rows", "anatomy_rows",
        ))


@dataclass(frozen=True)
class ZeroWrapWeightedMellinReport:
    exact_viols: int
    parseval_max_err: float
    inv_succ_viols: int
    any_breaks_96693_ceiling: bool
    parseval_rows: Tuple[Dict[str, object], ...]
    subshell_rows: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return _dict_fields(self, (
            "exact_viols", "parseval_max_err", "inv_succ_viols",
            "any_breaks_96693_ceiling", "parseval_rows", "subshell_rows",
        ))


@dataclass(frozen=True)
class ThreeAdicCumulantReport:
    exact_viols: int
    parity_mod3_viols: int
    v3_ultrametric_viols: int
    rows: Tuple[Dict[str, object], ...]
    screening: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return _dict_fields(self, ("exact_viols", "parity_mod3_viols", "v3_ultrametric_viols", "rows", "screening"))


@dataclass(frozen=True)
class MultiSplitMitmSyzygyReport:
    exact_viols: int
    mitm_lock_viols: int
    rows: Tuple[Dict[str, object], ...]
    screening: Tuple[Dict[str, object], ...]

    def to_dict(self) -> Dict[str, object]:
        return _dict_fields(self, ("exact_viols", "mitm_lock_viols", "rows", "screening"))


def audit_pascal_ray_greens_and_cancellation_anatomy(
    max_bits: int = 14, max_slice_bits: int = 10, p_val: float = LOG2_DIV_LOG3,
) -> PascalRayGreensReport:
    """Audit exact Pascal-triangle ray Green's expansions, phase defects, Jensen, & mod-3 anatomy."""
    q0_val = 1.0 - p_val
    rho = (p_val * p_val) + (q0_val * q0_val)
    mu_tbl = exact_mu_table(max_bits, p_val=p_val)
    h_tbl = hamming_slice_table(max_slice_bits)

    def _chk_mu_ray(a_v: int) -> Tuple[int, float, int, float, int, List[Dict[str, object]]]:
        max_v = max(1, min(4, int(math.floor((max_bits - 1) * math.log(2.0) / math.log(3.0)))))
        ker, tail = _ray_green_table(p_val, a_v, max_bits, max_v)

        def _chk_bv(b_v: Tuple[int, int]) -> Tuple[int, float, int, float, int]:
            b_len, v_dep = b_v
            mod_b, mod_p = 1 << b_len, 1 << (b_len - 1)
            r_cur = (a_v * (3 ** v_dep)) & (mod_b - 1)
            r_prev = (a_v * (3 ** (v_dep - 1))) & (mod_b - 1)
            ph = _e2pow(b_len, a_v * (3 ** (v_dep - 1))).conjugate()
            rhs_1 = q0_val * mu_tbl[b_len - 1][r_cur & (mod_p - 1)] + p_val * ph * mu_tbl[b_len - 1][r_prev & (mod_p - 1)]
            step_v = 0 if abs(mu_tbl[b_len][r_cur] - rhs_1) < 1e-12 else 1
            green_rhs = tail[(b_len, v_dep)] + sum(
                map(lambda t_i: ker[(b_len, v_dep, t_i)] * mu_tbl[b_len - t_i][a_v & ((1 << (b_len - t_i)) - 1)], range(v_dep, b_len + 1))
            )
            g_err = abs(mu_tbl[b_len][r_cur] - green_rhs)

            def _def_ok(t_i: int) -> int:
                nb_w = float(math.comb(t_i - 1, v_dep - 1)) * (p_val ** v_dep) * (q0_val ** (t_i - v_dep))
                kv = ker[(b_len, v_dep, t_i)]
                bd = nb_w * (math.pi * float(a_v) * float((3 ** v_dep) - 1) / float(1 << (b_len - t_i + 1)))
                return 0 if (abs(kv) <= nb_w * (1.0 + 1e-11) + 1e-13 and abs(kv - nb_w) <= bd * (1.0 + 1e-9) + 1e-13) else 1

            def_v = sum(map(_def_ok, range(v_dep, b_len + 1)))
            nb_sum = sum(map(lambda t_i: float(math.comb(t_i - 1, v_dep - 1)) * (p_val ** v_dep) * (q0_val ** (t_i - v_dep)), range(v_dep, b_len + 1)))
            tl_sum = sum(map(lambda j_i: float(math.comb(b_len, j_i)) * (p_val ** j_i) * (q0_val ** (b_len - j_i)), range(v_dep)))
            jen_lhs = sum(map(lambda t_i: float(math.comb(t_i - 1, v_dep - 1)) * (p_val ** v_dep) * (q0_val ** (t_i - v_dep)) * (rho ** (-t_i)), range(v_dep, b_len + 1)))
            return (step_v, g_err, def_v, abs((nb_sum + tl_sum) - 1.0), 0 if jen_lhs <= ((2.0 * p_val - 1.0) ** (-v_dep)) * (1.0 + 1e-10) else 1)

        pairs = tuple(chain.from_iterable(map(lambda b_i: tuple(map(lambda v_i: (b_i, v_i), range(1, max_v + 1))), range(4, max_bits + 1))))
        res = tuple(map(_chk_bv, pairs))
        row_l = list(
            map(
                lambda v_i: {
                    "a": a_v, "v": v_i, "B": max_bits,
                    "emp_abs_sq": round(abs(mu_tbl[max_bits][(a_v * (3 ** v_i)) & ((1 << max_bits) - 1)]) ** 2, 6),
                    "jensen_ub": round(((2.0 * p_val - 1.0) ** (-v_i)) * (rho ** max_bits), 6),
                    "saddle_pred": round((3.0 ** (-math.log2(rho) * float(v_i))) * ((2.0 * p_val - 1.0) ** 2) * (rho ** (max_bits - 1)), 6),
                    "cross_t_ratio": round(((2.0 * p_val - 1.0) ** (-v_i)) / (3.0 ** (-math.log2(rho) * float(v_i))), 4),
                },
                range(1, max_v + 1),
            )
        )
        return (sum(map(lambda x: x[0], res)), max(map(lambda x: x[1], res)), sum(map(lambda x: x[2], res)), max(map(lambda x: x[3], res)), sum(map(lambda x: x[4], res)), row_l)

    mu_res = tuple(map(_chk_mu_ray, (1, 5, 7, 11)))
    mu_v = sum(map(lambda x: x[0], mu_res))
    max_g_err = max(map(lambda x: x[1], mu_res))
    def_v = sum(map(lambda x: x[2], mu_res))
    max_c_err = max(map(lambda x: x[3], mu_res))
    jen_v = sum(map(lambda x: x[4], mu_res))
    ray_rows = tuple(chain.from_iterable(map(lambda x: x[5], mu_res)))

    def _chk_slice_b(b_len: int) -> int:
        mod_b, mod_p = 1 << b_len, 1 << (b_len - 1)
        triples = tuple(
            chain.from_iterable(
                map(lambda a_v: tuple(chain.from_iterable(map(lambda m_v: ((a_v, m_v, 1), (a_v, m_v, 2)), range(1, b_len)))), (1, 5, 7))
            )
        )
        return sum(
            map(
                lambda amv: 0 if abs(
                    h_tbl[b_len][amv[1]][(amv[0] * (3 ** amv[2])) & (mod_b - 1)]
                    - (
                        h_tbl[b_len - 1][amv[1]][(amv[0] * (3 ** amv[2])) & (mod_p - 1)]
                        + _e2pow(b_len, amv[0] * (3 ** (amv[2] - 1))).conjugate()
                        * h_tbl[b_len - 1][amv[1] - 1][(amv[0] * (3 ** (amv[2] - 1))) & (mod_p - 1)]
                    )
                ) < 1e-11 else 1,
                triples,
            )
        )

    slice_v = sum(map(_chk_slice_b, range(4, max_slice_bits + 1)))

    def _sib_chk_b(b_len: int) -> Tuple[int, Dict[str, object]]:
        mod_b, half = 1 << b_len, 1 << (b_len - 1)
        inv3 = pow(3, -1, mod_b)
        pref = 4.0 * p_val * q0_val
        sv = sum(
            map(
                lambda rv: 0 if abs(
                    ((abs(mu_tbl[b_len][rv]) ** 2) - (abs(mu_tbl[b_len][rv + half]) ** 2))
                    - pref * (_e2pow(b_len, (rv * inv3) & (mod_b - 1)) * mu_tbl[b_len - 1][rv] * mu_tbl[b_len - 1][(rv * inv3) & (half - 1)].conjugate()).real
                ) < 1e-12 else 1,
                range(1, half, 2),
            )
        )
        reps, dlog = dlog_shell_reps(b_len)
        n_ord, k_half = len(reps), b_len >> 1
        odd_u = tuple(range(1, n_ord, 2))
        main_val = float(1 << (k_half - 1)) * ((2.0 * p_val - 1.0) ** 2) * (rho ** (b_len - 1))
        c_hat = radix2_fft(reduce(lambda buf, rv: (buf.__setitem__(dlog[rv], buf[dlog[rv]] + 1.0) or buf), range(1, 1 << k_half, 2), [0.0j] * n_ord))
        f_all = tuple(map(lambda rv: complex(abs(mu_tbl[b_len][rv]) ** 2, 0.0), reps))
        s_mod = tuple(map(lambda rv: abs(signed_mod(rv, mod_b)), reps))
        v3_l = tuple(map(v3, s_mod))
        a_l = tuple(map(lambda p: p[0] // (3 ** p[1]), zip(s_mod, v3_l)))

        def _pair_cs(mask_fn) -> Tuple[float, float]:
            e_sub = radix2_fft(tuple(map(lambda i: f_all[i] if mask_fn(i) else 0.0j, range(n_ord))))
            sv_ = sum(map(lambda u: (e_sub[u] * c_hat[u].conjugate()).real, odd_u)) / float(n_ord)
            cv_ = math.sqrt(sum(map(lambda u: abs(e_sub[u]) ** 2, odd_u)) * sum(map(lambda u: abs(c_hat[u]) ** 2, odd_u))) / float(n_ord)
            return (sv_ / main_val, cv_ / main_val)

        s_tot, cs_tot = _pair_cs(lambda _i: True)
        s_m0, cs_m0 = _pair_cs(lambda i: v3_l[i] >= 1)
        s_m12, cs_m12 = _pair_cs(lambda i: v3_l[i] == 0)
        distinct_a = tuple(sorted(set(a_l)))
        ray_cs = sum(map(lambda ak: _pair_cs(lambda i: a_l[i] == ak)[1], distinct_a[: min(64, len(distinct_a))]))
        return (sv, {
            "B": b_len, "k": k_half, "s_tot": round(s_tot, 4), "cs_tot": round(cs_tot, 4),
            "s_3div": round(s_m0, 4), "cs_3div": round(cs_m0, 4), "s_cop3": round(s_m12, 4),
            "cs_cop3": round(cs_m12, 4), "ray_cs_top64": round(ray_cs, 4), "n_rays": len(distinct_a),
        })

    anat_res = tuple(map(_sib_chk_b, filter(lambda b: b <= max_bits, (8, 10, 12, 14))))
    sib_v = sum(map(lambda x: x[0], anat_res))
    return PascalRayGreensReport(
        exact_viols=mu_v + slice_v + (0 if max_g_err < 1e-11 else 1) + def_v + (0 if max_c_err < 1e-12 else 1) + jen_v + sib_v,
        mu_ray_viols=mu_v, slice_ray_viols=slice_v, green_recon_max_err=max_g_err,
        phase_defect_viols=def_v, conserv_max_err=max_c_err, jensen_viols=jen_v,
        sibling_mod3_viols=sib_v, ray_rows=ray_rows, anatomy_rows=tuple(map(lambda x: x[1], anat_res)),
    )


def audit_zero_wrap_weighted_mellin_and_bilinear_subshell(
    max_bits: int = 14, p_val: float = LOG2_DIV_LOG3,
) -> ZeroWrapWeightedMellinReport:
    """Audit exact zero-wrap weighted Mellin Parseval law & bilinear sub-shell CS projection."""
    rho = (p_val * p_val) + ((1.0 - p_val) ** 2)
    cases = ((6, 2, 1), (8, 3, 2), (9, 3, 2), (10, 3, 3), (11, 4, 3), (12, 4, 3))

    def _chk_case(case: Tuple[int, int, int]) -> Tuple[float, int, Dict[str, object]]:
        l_b, k_w, d_p = case
        zw_ok = (3 ** d_p) * (1 << k_w) < (1 << (l_b + 1))
        lhs = sum(map(lambda u: (abs(_mellin_lambda(p_val, l_b, u) / (2.0 * rho)) ** (2 * d_p)) * (abs(_short_char_sum(k_w, l_b, u)) ** 2), range(1 << l_b))) / float(1 << l_b)
        c0 = _binom_diff_coeff(p_val, d_p, 0)
        rhs = float(1 << (k_w - 1)) * c0 + sum(
            map(lambda h_i: 2.0 * _binom_diff_coeff(p_val, d_p, h_i) * float(sum(map(lambda j: 1 if (3 ** h_i) * (2 * j + 1) < (1 << k_w) else 0, range(1 << (k_w - 1))))), range(1, d_p + 1))
        )
        err = abs(lhs - rhs) / max(1.0, abs(rhs))
        inv_v = 0 if c0 >= (1.0 / float(d_p + 1)) - 1e-12 else 1
        return (err if zw_ok else 0.0, inv_v, {
            "l": l_b, "k": k_w, "D": d_p, "zw_ok": zw_ok, "cD0": round(c0, 6),
            "inv_D1": round(1.0 / float(d_p + 1), 6),
            "lhs_norm": round(lhs / float(1 << (k_w - 1)), 6),
            "rhs_norm": round(rhs / float(1 << (k_w - 1)), 6), "rel_err": err,
        })

    p_res = tuple(map(_chk_case, cases))
    max_p_err = max(map(lambda x: x[0], p_res))
    inv_v_tot = sum(map(lambda x: x[1], p_res))
    mu_tbl = exact_mu_table(max_bits, p_val=p_val)

    def _scan_subshell(b_len: int) -> Dict[str, object]:
        l_b, k_h = b_len - 2, b_len >> 1
        reps, dlog = dlog_shell_reps(b_len)
        n_ord = len(reps)
        main_val = float(1 << (k_h - 1)) * ((2.0 * p_val - 1.0) ** 2) * (rho ** (b_len - 1))
        c_hat = radix2_fft(reduce(lambda buf, rv: (buf.__setitem__(dlog[rv], buf[dlog[rv]] + 1.0) or buf), range(1, 1 << k_h, 2), [0.0j] * n_ord))
        e_all = radix2_fft(tuple(map(lambda rv: complex(abs(mu_tbl[b_len][rv]) ** 2, 0.0), reps)))
        odd_u = tuple(range(1, n_ord, 2))
        base_cs = math.sqrt(sum(map(lambda u: abs(e_all[u]) ** 2, odd_u)) * sum(map(lambda u: abs(c_hat[u]) ** 2, odd_u))) / (float(n_ord) * main_val)

        def _bucket(l1: int) -> float:
            step = 1 << l1
            return sum(map(lambda u0: abs(sum(map(lambda u: (e_all[u] * c_hat[u].conjugate()).real, range(u0, n_ord, step)))), range(1, min(step, n_ord), 2))) / (float(n_ord) * main_val)

        half_v = _bucket(max(2, l_b // 2))
        l1_top_v = _bucket(l_b)
        return {
            "B": b_len, "k": k_h, "base_cs": round(base_cs, 4),
            "half_l1": max(2, l_b // 2), "half_val": round(half_v, 4),
            "l1_top_val": round(l1_top_v, 4), "below_1": half_v < 1.0,
        }

    subshell_rows = tuple(map(_scan_subshell, filter(lambda b: b <= max_bits, (8, 10, 12, 14))))
    breaks = len(subshell_rows) >= 3 and all(bool(r["below_1"]) for r in subshell_rows)
    return ZeroWrapWeightedMellinReport(
        exact_viols=(0 if max_p_err < 1e-10 else 1) + inv_v_tot,
        parseval_max_err=max_p_err, inv_succ_viols=inv_v_tot,
        any_breaks_96693_ceiling=breaks,
        parseval_rows=tuple(map(lambda x: x[2], p_res)), subshell_rows=subshell_rows,
    )


def audit_run_pair_three_adic_cumulant_and_carry_correlation() -> ThreeAdicCumulantReport:
    """Audit exact `3`-adic parity/ultrametric rules, log_3 cumulant, & lag-1 carry correlations."""
    def _audit_one(spec: Tuple[str, int, int, int, int]) -> Dict[str, object]:
        label, a_val, c_val, x0, h_len = spec
        _st, _tm, u_v, r_v, q_v = _extract_general_run_pairs(ShortcutMap(a_val, c_val).orbit(x0, h_len))
        if a_val != 3 or len(r_v) < 3:
            return {"label": label, "k": 0, "par_v": 0, "ult_v": 0, "log3_cum_mod729": 0, "corr_u_r": 0.0, "corr_r_unext": 0.0, "odd_r_frac": 0.0}

        def _chk(i: int) -> Tuple[int, int]:
            crhs = c_val * ((1 << r_v[i]) - 1)
            va, vb = u_v[i] + v3(q_v[i]), v3(crhs)
            uv = (0 if v3(q_v[i + 1]) == min(va, vb) else 1) if va != vb else (0 if v3(q_v[i + 1]) >= va else 1)
            return (0 if ((q_v[i + 1] % 3) == 0) == ((crhs % 3) == 0) else 1, uv)

        chks = tuple(map(_chk, range(len(r_v))))
        log3_cum = sum(map(lambda i: _padic_log3_series(c_val * ((1 << r_v[i]) - 1) + (3 ** u_v[i]) * q_v[i], c_val * ((1 << r_v[i]) - 1), 6), filter(lambda i: r_v[i] % 2 == 1, range(len(r_v))))) % 729
        uf, rf = tuple(map(float, u_v)), tuple(map(float, r_v))
        return {
            "label": label, "k": len(r_v), "par_v": sum(map(lambda x: x[0], chks)),
            "ult_v": sum(map(lambda x: x[1], chks)), "log3_cum_mod729": log3_cum,
            "corr_u_r": round(_corr_pair(uf[:-1], rf), 4),
            "corr_r_unext": round(_corr_pair(rf, uf[1:]), 4),
            "odd_r_frac": round(float(sum(map(lambda r: r & 1, r_v))) / float(len(r_v)), 4),
        }

    rows = tuple(map(_audit_one, _benchmark_specs()))
    p_tot, u_tot = sum(map(lambda r: int(r["par_v"]), rows)), sum(map(lambda r: int(r["ult_v"]), rows))

    def _lag1_pred(orb: Orbit) -> bool:
        if orb.map.a != 3 or orb.map.c <= 0 or (orb.x0 + orb.map.c) > ((orb.horizon + 3) ** 10):
            return False
        _st, _tm, u_v, r_v, _q_v = _extract_general_run_pairs(orb)
        return len(r_v) >= 5 and _corr_pair(tuple(map(float, r_v)), tuple(map(float, u_v[1:]))) < -0.15

    scr = WuScreeningHarness(horizon=600, max_record_bits=14).screen(
        FunctionalHypothesis("round6_lag1_r_unext_corr_lt_neg015_coupled", _lag1_pred)
    )
    return ThreeAdicCumulantReport(exact_viols=p_tot + u_tot, parity_mod3_viols=p_tot, v3_ultrametric_viols=u_tot, rows=rows, screening=(scr.to_summary_dict(),))


def audit_multisplit_mitm_resultant_and_syzygy(max_l: int = 14) -> MultiSplitMitmSyzygyReport:
    """Baby Problem C: exact `m = 3` interior MITM locks, block-syzygy rank, & Sylvester resultant."""
    def _audit_one(spec: Tuple[str, int, int, int, int]) -> Dict[str, object]:
        label, a_val, c_val, x0, h_len = spec
        orb = ShortcutMap(a_val, c_val).orbit(x0, h_len)
        bits, st = tuple(map(orb.word.bit, range(orb.word.length))), orb.states
        if a_val != 3 or h_len < 16:
            return {"label": label, "m_cuts": 0, "lock_ok": True, "syz_rk": 0, "syz_v2": 0, "syz_v3": 0, "res_v2": 0, "res_v3": 0}
        cuts = tuple(map(lambda j: ((j + 1) * h_len) // 4, range(3)))

        def _chk_cut(t_c: int) -> Tuple[int, int, int, int, int]:
            c_p, m_p = _word_c_and_m(bits[:t_c])
            c_f, m_f = _word_c_and_m(bits[t_c:])
            mod3, mod2 = 3 ** m_p, 1 << (h_len - t_c)
            r3 = (c_val * c_p * pow((1 << t_c) % mod3, -1, mod3)) % mod3 if m_p > 0 else 0
            r2 = (-c_val * c_f * pow(pow(3, m_f, mod2), -1, mod2)) % mod2 if mod2 > 1 else 0
            xt = st[t_c]
            return (0 if (((xt >= mod3) or r3 == xt) and ((xt >= mod2) or r2 == xt)) else 1, c_p, m_p, c_f, m_f)

        cr = tuple(map(_chk_cut, cuts))
        syz_m = ((1, x0 + c_val, 1, 1),) + tuple(map(lambda i: (1, st[cuts[i]] + c_val, cr[i][1] % (1 << min(max_l, 20)), cr[i][3] % (1 << min(max_l, 20))), range(3)))
        syz_rk, syz_det = _mat_rank_det_int(syz_m)
        p_poly = tuple(map(lambda i: max(1, cr[i][1] % 997), range(3)))
        q_poly = tuple(map(lambda i: max(1, cr[i][3] % 997), range(3)))
        _sr, syl_det = _mat_rank_det_int(_sylvester_matrix(p_poly, q_poly))
        return {
            "label": label, "m_cuts": 3, "lock_ok": sum(map(lambda x: x[0], cr)) == 0,
            "syz_rk": syz_rk,
            "syz_v2": v2(abs(syz_det)) if syz_det != 0 else -1, "syz_v3": v3(abs(syz_det)) if syz_det != 0 else -1,
            "res_v2": v2(abs(syl_det)) if syl_det != 0 else -1, "res_v3": v3(abs(syl_det)) if syl_det != 0 else -1,
        }

    rows = tuple(map(_audit_one, _benchmark_specs()))
    lv = sum(map(lambda r: 0 if r["lock_ok"] else 1, rows))

    def _syz_val_pred(orb: Orbit) -> bool:
        if orb.map.a != 3 or orb.map.c <= 0 or (orb.x0 + orb.map.c) > ((orb.horizon + 3) ** 10) or orb.horizon < 16:
            return False
        bits = tuple(map(orb.word.bit, range(orb.word.length)))
        cuts = tuple(map(lambda j: ((j + 1) * orb.horizon) // 4, range(3)))
        syz_m = ((1, orb.x0 + orb.map.c, 1, 1),) + tuple(
            map(lambda tc: (1, orb.states[tc] + orb.map.c, _word_c_and_m(bits[:tc])[0] % (1 << 20), _word_c_and_m(bits[tc:])[0] % (1 << 20)), cuts)
        )
        _rk, det_v = _mat_rank_det_int(syz_m)
        return det_v == 0 or (v2(abs(det_v)) + v3(abs(det_v))) >= 4

    scr = WuScreeningHarness(horizon=600, max_record_bits=14).screen(
        FunctionalHypothesis("round6_multisplit_syz_v2v3_lt_4_coupled", _syz_val_pred)
    )
    return MultiSplitMitmSyzygyReport(exact_viols=lv, mitm_lock_viols=lv, rows=rows, screening=(scr.to_summary_dict(),))


class PascalRayGreensSignedMellinAnalyzer:
    """OOP facade running all four Round-6 ray Green's, weighted Mellin, cumulant, & MITM audits."""

    def run_all(self, max_bits: int = 14, max_slice_bits: int = 10) -> Dict[str, object]:
        a1 = audit_pascal_ray_greens_and_cancellation_anatomy(max_bits=max_bits, max_slice_bits=max_slice_bits)
        a2 = audit_zero_wrap_weighted_mellin_and_bilinear_subshell(max_bits=max_bits)
        a3 = audit_run_pair_three_adic_cumulant_and_carry_correlation()
        a4 = audit_multisplit_mitm_resultant_and_syzygy(max_l=max_bits)
        tot_viols = a1.exact_viols + a2.exact_viols + a3.exact_viols + a4.exact_viols
        any_pass = any(
            map(
                lambda rep: bool(rep["overall_passed"]) and int(rep["champion_fp_count"]) == 0 and int(rep["nonperiodic_3x1_fps"]) == 0,
                chain(a3.screening, a4.screening),
            )
        )
        return {
            "exact_viols": tot_viols,
            "any_breaks_96693_ceiling": a2.any_breaks_96693_ceiling,
            "any_regime_b_pass": any_pass,
            "audit1_pascal_ray_greens": a1.to_dict(),
            "audit2_zero_wrap_weighted_mellin": a2.to_dict(),
            "audit3_three_adic_cumulant": a3.to_dict(),
            "audit4_multisplit_mitm_syzygy": a4.to_dict(),
        }


__all__ = (
    "MultiSplitMitmSyzygyReport",
    "PascalRayGreensReport",
    "PascalRayGreensSignedMellinAnalyzer",
    "ThreeAdicCumulantReport",
    "ZeroWrapWeightedMellinReport",
    "audit_multisplit_mitm_resultant_and_syzygy",
    "audit_pascal_ray_greens_and_cancellation_anatomy",
    "audit_run_pair_three_adic_cumulant_and_carry_correlation",
    "audit_zero_wrap_weighted_mellin_and_bilinear_subshell",
)

# APAF Bioinformatics | pascal_ray_greens_and_signed_mellin_probe.py | Approved | 2026-12-20
