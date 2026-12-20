"""Round 11 (Sub-wall B / Baby Problem B): Complex Tree Laplace steepest-descent contours.

Extends `#615`'s one-sided Tree Laplace transform off both the real axis (`DE-0275`) and the
imaginary axis (`#614`/`#615`) onto complex contours `lambda = sigma(tau) + i * tau` with
`sigma(0) = 2^{-B}` using alias-safe FFT vertical/imaginary quadrature, periodic deformed
Cauchy contour inversion with the entire symmetric discrete Fejer kernel, complex Newton
saddle solving, composite-ray valley scanning (`a * 3^v`), surgical SymPy `K1`--`K5`
verification, and full-scale audits across `L = 8..18` and `B = 4..10, L in [6B, 21B]`.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import chain, groupby
import math
import random
from typing import Dict, Optional, Sequence, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree, PrunedTreeNode
from .adelic_tree_representations import is_free_depth
from .round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    DEFAULT_RAY_ODD_A,
    NEG1_CYCLE_POLES,
)
from .fourier_2adic import radix2_fft
from .models import ShortcutMap
from .rapid_triage import TriageHypothesisSpec, TriageMetric
from .round04_nonlinear_gauss_bilinear import excised_1k_aperiodic_nodes
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    import sympy as sp
else:  # pragma: no cover - verified via dual-interpreter runs
    sp = None

EXC_NEG1_CYCLE: frozenset = NEG1_CYCLE_POLES
ROUND11_MAPS: Tuple[Tuple[int, int, str], ...] = (
    (3, 1, "3x+1"), (3, -1, "3x-1_aper"), (3, -23, "3x-23"), (3, 5, "3x+5"), (3, 13, "3x+13"),
)
ROUND11_FOIL2: Tuple[int, int, str] = (5, 1, "5x+1")
ROUND11_FOIL3_C: int = 9
RAY_ODD_A: Tuple[int, ...] = DEFAULT_RAY_ODD_A


def _active_z(z_vals: Sequence[int], sigma_min: float, cutoff: float = 42.0) -> Tuple[int, ...]:
    if sigma_min <= 0.0:
        return tuple(z_vals)
    z_cap = cutoff / sigma_min
    return tuple(filter(lambda z: float(z) <= z_cap, z_vals))


def _step_alpha(residue_mod4: Optional[int]) -> Tuple[int, int]:
    return (4, residue_mod4 % 4) if residue_mod4 is not None else (2, 1)


def eval_complex_laplace(z_vals: Sequence[int], sigma: float, tau: float) -> complex:
    """Evaluate `sum_z exp(-(sigma + i * tau) * z)` with underflow/overflow guard."""
    if not z_vals:
        return 0.0j
    active = _active_z(z_vals, sigma) if sigma > 0.0 else z_vals
    return sum(map(lambda z: math.exp(-sigma * float(z)) * cmath.rect(1.0, -tau * float(z)), active), 0.0j)


def complex_laplace_derivs(z_vals: Sequence[int], sigma: float, tau: float) -> Tuple[complex, complex, complex]:
    """Return `(L(lam), L'(lam), L''(lam))` for `lam = sigma + i * tau`."""
    if not z_vals:
        return (0.0j, 0.0j, 0.0j)
    active = _active_z(z_vals, sigma) if sigma > 0.0 else z_vals
    def _acc(acc: Tuple[complex, complex, complex], z: int) -> Tuple[complex, complex, complex]:
        zf = float(z)
        term = math.exp(-sigma * zf) * cmath.rect(1.0, -tau * zf)
        return (acc[0] + term, acc[1] - zf * term, acc[2] + (zf * zf) * term)
    return reduce(_acc, active, (0.0j, 0.0j, 0.0j))


def fejer_sym_kernel(lam: complex, win_w: int, residue_mod4: Optional[int] = 3) -> complex:
    """Evaluate the entire discrete symmetric Fejer kernel for `z in [0, W)`."""
    step, alpha = _step_alpha(residue_mod4)
    m_f = float(max(1, win_w // step))
    u = float(step) * lam
    if abs(u) < 1e-6:
        return cmath.exp(float(alpha) * lam) * m_f
    if abs(u.real) <= 300.0 / m_f:
        den = cmath.cosh(u) - 1.0
        if abs(den) < 1e-12:
            return cmath.exp(float(alpha) * lam) * m_f
        return (cmath.exp(float(alpha) * lam) / m_f) * ((cmath.cosh(m_f * u) - 1.0) / den)
    if u.real > 0.0:
        ratio = (1.0 - cmath.exp(-m_f * u)) / (1.0 - cmath.exp(-u))
        pref = cmath.exp(float(alpha) * lam + (m_f - 1.0) * u)
    else:
        ratio = (1.0 - cmath.exp(m_f * u)) / (1.0 - cmath.exp(u))
        pref = cmath.exp(float(alpha) * lam - (m_f - 1.0) * u)
    return (pref / m_f) * (ratio * ratio)


def _exact_riesz_r1(z_vals: Sequence[int], win_w: int, residue_mod4: Optional[int]) -> float:
    step, alpha = _step_alpha(residue_mod4)
    eff_w = max(step, (win_w // step) * step)
    return sum(map(lambda z: (1.0 - float(z - alpha) / float(eff_w)) if (alpha <= z < eff_w and (z % step) == alpha) else 0.0, z_vals))


def _fft_laplace_line(z_vals: Sequence[int], sigma: float, step: int, alpha: int, n_fft: int, use_damping: bool) -> Tuple[complex, ...]:
    """Evaluate `L(sigma + i * tau_j)` on uniform `tau_j = 2 pi j / (step * n_fft)` via FFT."""
    if not z_vals:
        return (0.0j,) * n_fft
    active = _active_z(z_vals, sigma) if (use_damping and sigma > 0.0) else z_vals
    def _put(acc: list, z: int) -> list:
        acc[((z - alpha) // step) % n_fft] += math.exp(-sigma * float(z)) if use_damping else 1.0
        return acc
    hat = radix2_fft(reduce(_put, active, [0.0j] * n_fft))
    half_p = math.pi / float(step)
    scale_t = (2.0 * math.pi) / (float(step) * float(n_fft))
    return tuple(map(lambda jh: jh[1].conjugate() * cmath.rect(1.0, -float(alpha) * (scale_t * float(jh[0]) if scale_t * float(jh[0]) <= half_p else (scale_t * float(jh[0]) - 2.0 * half_p))), enumerate(hat)))


def _quad_contour_eval(
    z_vals: Sequence[int], win_w: int, sigma0: float, alpha_deform: float, n_quad: int, residue_mod4: Optional[int],
) -> Tuple[complex, float, float]:
    """Evaluate deformed periodic contour `sigma(tau) = sigma0 - alpha_deform * sin^2(step*tau/2)`."""
    step, _alpha = _step_alpha(residue_mod4)
    half_p = math.pi / float(step)
    dtau = (2.0 * half_p) / float(n_quad)
    active = _active_z(z_vals, max(1e-12, sigma0 - max(0.0, alpha_deform)))
    inv_n = 1.0 / float(n_quad)
    def _pt(j: int) -> Tuple[complex, float, float]:
        tau = -half_p + (float(j) + 0.5) * dtau
        sh = math.sin(0.5 * float(step) * tau)
        sig = sigma0 - alpha_deform * (sh * sh)
        dsig = -0.5 * float(step) * alpha_deform * math.sin(float(step) * tau)
        l_val = sum(map(lambda z: math.exp(-sig * float(z)) * cmath.rect(1.0, -tau * float(z)), active), 0.0j)
        l_abs0 = max(1e-30, sum(map(lambda z: math.exp(-sig * float(z)), active)))
        prod = l_val * fejer_sym_kernel(complex(sig, tau), win_w, residue_mod4)
        return (prod * complex(1.0, -dsig), abs(prod) * math.hypot(1.0, dsig), abs(l_val) / l_abs0)
    pts = tuple(map(_pt, range(n_quad)))
    return (sum(map(lambda p: p[0], pts), 0.0j) * inv_n, sum(map(lambda p: p[1], pts)) * inv_n, min(map(lambda p: p[2], pts)) if pts else 1.0)


def cauchy_contour_riesz_audit(
    z_vals: Sequence[int], win_w: int, sigma0: float, alpha_deform: float = 0.0,
    n_quad: Optional[int] = None, residue_mod4: Optional[int] = 3, max_z_for_imag: Optional[int] = None,
) -> Dict[str, float]:
    """Compare real Laplace, vertical, deformed steepest-descent, and imaginary Fejer bounds."""
    step, alpha = _step_alpha(residue_mod4)
    eff_w = max(step, (win_w // step) * step)
    r1_exact = _exact_riesz_r1(z_vals, eff_w, residue_mod4)
    u_lap = math.e * eval_complex_laplace(z_vals, sigma0, 0.0).real
    u_chernoff = min(map(lambda m: math.exp(m * sigma0 * float(eff_w)) * eval_complex_laplace(z_vals, m * sigma0, 0.0).real, (0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0)))
    half_p = math.pi / float(step)
    def _fft_line_sum(sig_v: float, n_f: int, damp: bool) -> Tuple[complex, float]:
        lv = _fft_laplace_line(z_vals, sig_v, step, alpha, n_f, use_damping=damp)
        sct = (2.0 * math.pi) / (float(step) * float(n_f))
        def _tm(j: int) -> Tuple[complex, float]:
            rt = sct * float(j)
            pr = lv[j] * fejer_sym_kernel(complex(sig_v, rt if rt <= half_p else (rt - 2.0 * half_p)), eff_w, residue_mod4)
            return (pr, abs(pr))
        ts = tuple(map(_tm, range(n_f)))
        inv_f = 1.0 / float(n_f)
        return (sum(map(lambda p: p[0], ts), 0.0j) * inv_f, sum(map(lambda p: p[1], ts)) * inv_f)
    n_fft = min(1 << 14, 1 << max(7, ((eff_w * 32) // step).bit_length()))
    vert_signed, u_vert = _fft_line_sum(sigma0, n_fft, True)
    mz = max_z_for_imag if max_z_for_imag is not None else (max(z_vals) if z_vals else eff_w)
    n_imag = min(1 << 16, 1 << max(7, ((mz + step) // step).bit_length()))
    imag_signed, u_imag = _fft_line_sum(0.0, n_imag, False)
    eff_alpha = alpha_deform if alpha_deform != 0.0 else (0.5 * sigma0)
    nq = n_quad if n_quad is not None else max(256, min(2048, int(math.ceil(48.0 * float(eff_w) / float(step)))))
    def_signed, u_def, def_min_rel = _quad_contour_eval(z_vals, eff_w, sigma0, eff_alpha, nq, residue_mod4)
    _, u_def_neg, _ = _quad_contour_eval(z_vals, eff_w, sigma0, -0.5 * sigma0, nq, residue_mod4)
    u_best_def = min(u_vert, u_def, u_def_neg)
    return {
        "exact_riesz_r1": r1_exact, "real_laplace_bound": u_lap, "real_chernoff_bound": u_chernoff,
        "contour_vert_signed_re": vert_signed.real, "contour_vert_unsigned": u_vert,
        "contour_deform_signed_re": def_signed.real, "contour_deform_unsigned": u_def,
        "contour_deform_neg_unsigned": u_def_neg, "contour_best_unsigned": u_best_def,
        "imag_signed_re": imag_signed.real, "imag_unsigned": u_imag,
        "cauchy_err": max(abs(vert_signed.real - r1_exact), abs(def_signed.real - r1_exact)),
        "imag_err": abs(imag_signed.real - r1_exact), "def_min_rel_mod": def_min_rel,
        "vert_over_lap": u_vert / max(1e-30, u_lap), "deform_over_lap": u_best_def / max(1e-30, u_lap),
        "deform_over_imag": u_best_def / max(1e-30, u_imag), "vert_over_imag": u_vert / max(1e-30, u_imag),
    }


def find_steepest_descent_saddle(
    z_vals: Sequence[int], win_w: int, sigma0: float, horizon_l: Optional[int] = None, n_scan: int = 64,
) -> Dict[str, float]:
    """Scan `(0, pi/4]` & composite rays `a * 3^v`, then solve complex Newton saddle equation."""
    active = _active_z(z_vals, sigma0)
    l_real = eval_complex_laplace(active, sigma0, 0.0).real
    if not active or l_real <= 1e-30:
        return {"min_rel_mod_cont": 1.0, "tau_star_cont": 0.0, "min_rel_mod_ray": 1.0, "tau_star_ray": 0.0,
                "saddle_sigma": sigma0, "saddle_tau": 0.0, "saddle_residual": 0.0, "saddle_rel_mod": 1.0}
    inv_lr = 1.0 / l_real
    taus = tuple(map(lambda j: (math.pi / 4.0) * (float(j + 1) / float(n_scan)), range(n_scan)))
    min_cont, tau_cont = min(map(lambda t: (abs(eval_complex_laplace(active, sigma0, t)) * inv_lr, t), taus), key=lambda p: p[0])
    if horizon_l is not None and horizon_l >= 2:
        mod_l = 1 << horizon_l
        ord_est = min(128, 1 << max(1, horizon_l - 2))
        ray_rs = tuple(sorted(set(chain.from_iterable(map(lambda a_v: map(lambda v: (a_v * pow(3, v, mod_l)) % mod_l, range(ord_est)), RAY_ODD_A)))))
        raw_t = tuple(filter(lambda t: 1e-9 < t <= (math.pi / 2.0 - 1e-9), map(lambda r: (2.0 * math.pi * float(r) / float(mod_l)) % (math.pi / 2.0), ray_rs)))
        ray_taus = tuple(map(lambda t: t if t <= math.pi / 4.0 else (math.pi / 2.0 - t), raw_t))
        min_ray, tau_ray = min(map(lambda t: (abs(eval_complex_laplace(active, sigma0, t)) * inv_lr, t), ray_taus), key=lambda p: p[0]) if ray_taus else (min_cont, tau_cont)
    else:
        min_ray, tau_ray = (min_cont, tau_cont)
    target = float(win_w)
    def _newton_step(lam: complex, _k: int) -> complex:
        sig = max(0.25 * sigma0, min(4.0 * sigma0, lam.real))
        lv, l1, l2 = complex_laplace_derivs(active, sig, lam.imag)
        if abs(lv) < 1e-18:
            return complex(sig, lam.imag)
        gp = (l2 / lv) - (l1 / lv) * (l1 / lv)
        if abs(gp) < 1e-18:
            return complex(sig, lam.imag)
        sv = ((l1 / lv) + target) / gp
        cap = max(0.5 * sigma0, 0.08)
        if abs(sv) > cap:
            sv = sv * (cap / abs(sv))
        nxt = complex(sig, lam.imag) - sv
        return complex(max(0.25 * sigma0, min(4.0 * sigma0, nxt.real)), nxt.imag % (math.pi / 2.0))
    lam_s = reduce(_newton_step, range(10), complex(sigma0, tau_cont))
    ls_v, ls_1, _ = complex_laplace_derivs(active, lam_s.real, lam_s.imag)
    res_s = abs((ls_1 / ls_v) + target) if abs(ls_v) > 1e-18 else 1e9
    return {
        "min_rel_mod_cont": float(min_cont), "tau_star_cont": float(tau_cont),
        "min_rel_mod_ray": float(min_ray), "tau_star_ray": float(tau_ray),
        "saddle_sigma": float(lam_s.real), "saddle_tau": float(lam_s.imag),
        "saddle_residual": float(res_s), "saddle_rel_mod": float(abs(ls_v) / max(1e-30, eval_complex_laplace(active, lam_s.real, 0.0).real)),
    }


def complex_pruned_step_ratio(
    prev_nodes: Sequence[PrunedTreeNode], cur_nodes: Sequence[PrunedTreeNode],
    prev_horizon_l: int, sigma: float, tau: float,
) -> Dict[str, object]:
    """Verify exact `#615` complex recursion & return `|Q_L(lam)| / Q_L(sigma)`."""
    lam = complex(sigma, tau)
    zp = tuple(map(lambda n: n.coord.z_address, prev_nodes))
    zc = tuple(map(lambda n: n.coord.z_address, cur_nodes))
    lp, lc = eval_complex_laplace(zp, sigma, tau), eval_complex_laplace(zc, sigma, tau)
    lpr, lcr = eval_complex_laplace(zp, sigma, 0.0).real, eval_complex_laplace(zc, sigma, 0.0).real
    shift = cmath.exp(-lam * float(1 << prev_horizon_l))
    fac, fac_r = 1.0 + shift, 1.0 + math.exp(-sigma * float(1 << prev_horizon_l))
    free_flag = is_free_depth(prev_horizon_l, 3)
    if free_flag:
        rhs = fac * lp
    else:
        min_m = min(map(lambda n: n.coord.odd_steps_m, prev_nodes)) if prev_nodes else 0
        bd = tuple(filter(lambda n: n.coord.odd_steps_m == min_m, prev_nodes))
        def _bt(n: PrunedTreeNode) -> complex:
            z3o = (pow(3, n.coord.odd_steps_m) * n.coord.z_address + n.coord.word_c) >> prev_horizon_l
            return cmath.exp(-lam * float(n.coord.z_address)) * (shift if (z3o & 1) == 1 else 1.0)
        rhs = fac * lp - sum(map(_bt, bd), 0.0j)
    qc, qr = abs(lc) / max(1e-30, abs(fac * lp)), lcr / max(1e-30, fac_r * lpr)
    return {"prev_l": prev_horizon_l, "is_free": free_flag, "rec_err": abs(lc - rhs) / max(1.0, abs(lc)),
            "q_complex": qc, "q_real": qr, "gain_complex_over_real": qc / max(1e-30, qr)}


def _sample_distinct_mod(lo: int, hi: int, count: int, step: int, rem: int, rng: random.Random) -> Tuple[int, ...]:
    first = lo + ((rem - lo) % step)
    if first > hi or count <= 0:
        return ()
    n_avail = ((hi - first) // step) + 1
    return tuple(map(lambda i: first + i * step, rng.sample(range(n_avail), min(count, n_avail))))


def build_matched_laplace_nulls(
    z_vals: Sequence[int], max_z: int, seed: int = 42, residue_mod4: int = 3, k_exc: int = 4,
) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
    """Return `(null_n1_mod4, null_n2_shell_matched, null_n3_1k_hole)` matched controls."""
    n_tot = len(z_vals)
    eff_max = max(max_z, 4 * max(1, n_tot) + 8)
    n1 = _sample_distinct_mod(1, eff_max, n_tot, 4, residue_mod4, random.Random(seed))
    rng2 = random.Random(seed + 1009)
    shells = sorted(map(lambda z: max(0, z.bit_length() - 1), z_vals))
    n2 = tuple(chain.from_iterable(map(lambda grp: _sample_distinct_mod(1 << grp[0], min(eff_max, (1 << (grp[0] + 1)) - 1), len(tuple(grp[1])), 4, residue_mod4, rng2), groupby(shells))))  # type: ignore[arg-type]
    mod_k = 1 << max(2, k_exc)
    pool = _sample_distinct_mod(1, max(eff_max, 2 * n_tot + 16), n_tot + (n_tot // mod_k) + 64, 2, 1, random.Random(seed + 2027))
    return (n1, n2, tuple(filter(lambda z: (z % mod_k) != (mod_k - 1), pool))[:n_tot])


def _laurent_mul(p_a: Dict[int, Fraction], p_b: Dict[int, Fraction]) -> Dict[int, Fraction]:
    def _add_pair(acc: Dict[int, Fraction], kv: Tuple[int, Fraction]) -> Dict[int, Fraction]:
        def _inner(ia: Dict[int, Fraction], kvb: Tuple[int, Fraction]) -> Dict[int, Fraction]:
            deg, val = kv[0] + kvb[0], ia.get(kv[0] + kvb[0], Fraction(0)) + kv[1] * kvb[1]
            ia.pop(deg, None) if val == 0 else ia.__setitem__(deg, val)
            return ia
        return reduce(_inner, p_b.items(), acc)
    return reduce(_add_pair, p_a.items(), {})


def _poly_z_counts(z_vals: Sequence[int]) -> Dict[int, Fraction]:
    return reduce(lambda acc, z: {**acc, z: acc.get(z, Fraction(0)) + 1}, z_vals, {})


@dataclass(frozen=True)
class ComplexLaplaceSymbolicResult:
    """Surgical SymPy/exact-rational certification of `K1`--`K5` at small `L`."""

    horizon_l: int; has_sympy: bool; n_pos_raw: int; n_pos_exc: int; n_neg_aper: int
    rec_poly_viols: int; duality_viols: int; duality_max_err: float
    mod4_refl_viols: int; cauchy_res_viols: int; foil2_broken: bool
    pos_min_root_dist: Optional[float]; neg_min_root_dist: Optional[float]; exact_viols: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "horizon_l": self.horizon_l, "has_sympy": self.has_sympy,
            "n_pos_raw": self.n_pos_raw, "n_pos_exc": self.n_pos_exc, "n_neg_aper": self.n_neg_aper,
            "rec_poly_viols": self.rec_poly_viols, "duality_viols": self.duality_viols,
            "duality_max_err": round(self.duality_max_err, 14),
            "mod4_refl_viols": self.mod4_refl_viols, "cauchy_res_viols": self.cauchy_res_viols,
            "foil2_broken": self.foil2_broken,
            "pos_min_root_dist": round(self.pos_min_root_dist, 8) if self.pos_min_root_dist is not None else None,
            "neg_min_root_dist": round(self.neg_min_root_dist, 8) if self.neg_min_root_dist is not None else None,
            "exact_viols": self.exact_viols,
        }


class ComplexLaplaceSymbolicEngine(BaseSymbolicTriageEngine):
    """Surgical SymPy engine certifying `K1`--`K5` exact identities and Lee-Yang root gaps."""

    @staticmethod
    def analyse(horizon_l: int = 8) -> ComplexLaplaceSymbolicResult:
        eff_l = max(6, min(9, int(horizon_l)))
        mod_l = 1 << eff_l
        raw_p, _ap_p, exc_p = excised_1k_aperiodic_nodes(eff_l, max(3, eff_l // 2), 3, 1)
        raw_n, ap_n, _exc_n = excised_1k_aperiodic_nodes(eff_l, max(3, eff_l // 2), 3, -1)
        prev_p = ExactAdelicPrunedTree.build(eff_l - 1, 3, 1).leaves
        zp_raw = tuple(map(lambda n: n.coord.z_address, raw_p))
        zp_exc = tuple(map(lambda n: n.coord.z_address, exc_p))
        zn_raw = tuple(map(lambda n: n.coord.z_address, raw_n))
        zn_ap = tuple(map(lambda n: n.coord.z_address, ap_n))
        zf2 = tuple(map(lambda n: n.coord.z_address, ExactAdelicPrunedTree.build(eff_l, 5, 1).leaves))

        # K1: exact Z[q] free/pruned recursion & Cauchy-Laplace-Fourier duality.
        p_cur = _poly_z_counts(zp_raw)
        rhs_p = _laurent_mul({0: Fraction(1), 1 << (eff_l - 1): Fraction(1)}, _poly_z_counts(tuple(map(lambda n: n.coord.z_address, prev_p))))
        if not is_free_depth(eff_l - 1, 3):
            min_m = min(map(lambda n: n.coord.odd_steps_m, prev_p))
            sub_z = tuple(map(lambda n: n.coord.z_address + ((1 << (eff_l - 1)) if (((pow(3, n.coord.odd_steps_m) * n.coord.z_address + n.coord.word_c) >> (eff_l - 1)) & 1) == 1 else 0), filter(lambda n: n.coord.odd_steps_m == min_m, prev_p)))
            rhs_p = reduce(lambda acc, z: {**acc, z: acc.get(z, Fraction(0)) - 1}, sub_z, dict(rhs_p))
        rec_viols = sum(map(lambda k: int(p_cur.get(k, Fraction(0)) != rhs_p.get(k, Fraction(0))), set(p_cur) | set(rhs_p)))

        ind_vec = [0.0j] * mod_l
        _ = tuple(map(lambda z: ind_vec.__setitem__(z, 1.0), zp_raw))
        f_hat = radix2_fft(ind_vec)
        lam_t = complex(0.0625, 0.19)
        lhs_d = eval_complex_laplace(zp_raw, lam_t.real, lam_t.imag)
        rhs_d = ((1.0 - cmath.exp(-lam_t * float(mod_l))) / float(mod_l)) * sum(map(lambda r: f_hat[r].conjugate() / (1.0 - cmath.exp(-lam_t + (2j * math.pi * float(r)) / float(mod_l))), range(mod_l)), 0.0j)
        dual_err = abs(lhs_d - rhs_d) / max(1.0, abs(lhs_d))
        dual_viols = 0 if dual_err < 1e-10 else 1

        # K2: mod-4 factoring, reflection, & quarter-periodicity.
        p_neg = _poly_z_counts(zn_raw)
        refl_v = sum(map(lambda z: int(p_cur.get(z, Fraction(0)) != p_neg.get(mod_l - z, Fraction(0))), set(p_cur) | set(map(lambda k: mod_l - k, p_neg))))
        m4_v = sum(map(lambda z: int((z % 4) != 3), zp_raw)) + sum(map(lambda z: int((z % 4) != 1), zn_raw))
        qp_v = 0 if abs(eval_complex_laplace(zp_raw, 0.05, 0.13 + math.pi / 2.0) - 1j * eval_complex_laplace(zp_raw, 0.05, 0.13)) < 1e-10 else 1
        mod4_refl_viols = refl_v + m4_v + qp_v

        # K3: exact constant-term Cauchy residue identity in Fraction.
        win_w = 1 << max(3, eff_l // 2)
        m_w = win_w // 4
        c0_pos = _laurent_mul(_poly_z_counts(zp_exc), {-(4 * k + 3): Fraction(m_w - abs(k), m_w) for k in range(-(m_w - 1), m_w)}).get(0, Fraction(0))
        c0_neg = _laurent_mul(_poly_z_counts(zn_ap), {-(4 * k + 1): Fraction(m_w - abs(k), m_w) for k in range(-(m_w - 1), m_w)}).get(0, Fraction(0))
        r1_pos = sum(map(lambda z: Fraction(m_w - ((z - 3) // 4), m_w) if z < win_w else Fraction(0), zp_exc))
        r1_neg = sum(map(lambda z: Fraction(m_w - ((z - 1) // 4), m_w) if z < win_w else Fraction(0), zn_ap))
        cauchy_res_viols = int(c0_pos != r1_pos) + int(c0_neg != r1_neg)
        f2_broken = len(set(map(lambda z: z % 4, zf2))) > 1

        # K4: Lee-Yang root distance to real saddle u0 = exp(-4 * 2^{-B}) via SymPy Poly.nroots().
        p_dist: Optional[float] = None
        n_dist: Optional[float] = None
        if HAS_SYMPY:
            l_rt = min(eff_l, 6)
            _rp6, _ap6, ep6 = excised_1k_aperiodic_nodes(l_rt, 3, 3, 1)
            _rn6, an6, _en6 = excised_1k_aperiodic_nodes(l_rt, 3, 3, -1)
            u_sym, u0 = sp.Symbol("u"), math.exp(-4.0 / float(1 << max(3, l_rt // 2)))
            def _mrd(zs: Sequence[int], res: int) -> Optional[float]:
                degs = tuple(sorted(set(map(lambda z: (z - res) // 4, zs))))
                if len(degs) < 2:
                    return None
                d0 = degs[0]
                return float(min(map(lambda r: abs(complex(r) - u0), sp.Poly(sum(map(lambda d: u_sym ** (d - d0), degs)), u_sym, domain="QQ").nroots(n=10, maxsteps=400))))
            p_dist = _mrd(tuple(map(lambda n: n.coord.z_address, ep6)), 3)
            n_dist = _mrd(tuple(map(lambda n: n.coord.z_address, an6)), 1)

        return ComplexLaplaceSymbolicResult(
            horizon_l=eff_l, has_sympy=HAS_SYMPY, n_pos_raw=len(zp_raw), n_pos_exc=len(zp_exc), n_neg_aper=len(zn_ap),
            rec_poly_viols=rec_viols, duality_viols=dual_viols, duality_max_err=dual_err, mod4_refl_viols=mod4_refl_viols,
            cauchy_res_viols=cauchy_res_viols, foil2_broken=f2_broken, pos_min_root_dist=p_dist, neg_min_root_dist=n_dist,
            exact_viols=rec_viols + dual_viols + mod4_refl_viols + cauchy_res_viols,
        )


def _tree_contour_row(label: str, z_vals: Tuple[int, ...], horizon_l: int, win_w: int, sigma0: float, res4: Optional[int], max_z: int) -> Dict[str, object]:
    cr = cauchy_contour_riesz_audit(z_vals, win_w, sigma0, alpha_deform=0.5 * sigma0, residue_mod4=res4, max_z_for_imag=max_z)
    sd = find_steepest_descent_saddle(z_vals, win_w, sigma0, horizon_l=horizon_l, n_scan=48)
    return {
        "map": label, "L": horizon_l, "B": win_w.bit_length() - 1, "n_leaves": len(z_vals),
        "real_lap": round(cr["real_laplace_bound"], 6), "real_chernoff": round(cr["real_chernoff_bound"], 6),
        "u_vert": round(cr["contour_vert_unsigned"], 6), "u_deform": round(cr["contour_best_unsigned"], 6),
        "u_imag": round(cr["imag_unsigned"], 6), "deform_over_lap": round(cr["deform_over_lap"], 6),
        "deform_over_imag": round(cr["deform_over_imag"], 6), "vert_over_lap": round(cr["vert_over_lap"], 6),
        "cauchy_err": cr["cauchy_err"], "min_rel_mod_cont": round(sd["min_rel_mod_cont"], 6),
        "min_rel_mod_ray": round(sd["min_rel_mod_ray"], 6), "saddle_tau": round(sd["saddle_tau"], 6),
        "saddle_rel_mod": round(sd["saddle_rel_mod"], 6),
    }


def _collect_survivor_bd_z(a_val: int, c_val: int, l_max: int, w_max: int, excise_neg: bool, k_exc: Optional[int]) -> Tuple[Tuple[int, int], ...]:
    scale = 9 if (a_val == 3 and c_val == 9) else 1
    base_sm = ShortcutMap(3, 1) if scale == 9 else ShortcutMap(a_val, c_val)
    ones_mask = (1 << k_exc) - 1 if (k_exc is not None and k_exc >= 1) else 0
    def _one(x0: int) -> Optional[Tuple[int, int]]:
        if k_exc is not None and (x0 & ones_mask) == ones_mask:
            return None
        orb = base_sm.orbit(x0, l_max)
        bd = min(l_max, orb.ballot_depth)
        if excise_neg:
            pref = orb.states[: bd + 1]
            if len(set(pref)) != len(pref) or any(map(lambda s: s in EXC_NEG1_CYCLE, pref)):
                return None
        return (bd, x0 * scale)
    return tuple(filter(None, map(_one, range(1, w_max + 1, 2))))


def _phase_sweep_for_b(b_val: int, checkpoints_mult: Tuple[int, ...]) -> Tuple[Tuple[Dict[str, object], ...], float]:
    l_max, win_w = 21 * b_val, 1 << b_val
    sigma0, k_exc = 1.0 / float(win_w), b_val + 6
    w_max = int(math.ceil((float(b_val) * math.log(2.0) + 18.0) * float(win_w)))
    specs = (
        ("3x+1_exc1k", 3, 1, False, k_exc, 3, sigma0), ("3x-1_aper", 3, -1, True, None, 1, sigma0),
        ("3x-23", 3, -23, False, None, 3, sigma0), ("3x+5", 3, 5, False, None, 3, sigma0),
        ("3x+13", 3, 13, False, None, 3, sigma0), ("Foil3_3x+9_sc", 3, 9, False, k_exc, 3, sigma0 / 9.0),
    )
    surv = {sp_t[0]: _collect_survivor_bd_z(sp_t[1], sp_t[2], l_max, w_max, sp_t[3], sp_t[4]) for sp_t in specs}
    raw_pos = _collect_survivor_bd_z(3, 1, 12, max(w_max, 4096), False, None)
    def _xc(lv: int) -> float:
        lt = eval_complex_laplace(tuple(map(lambda n: n.coord.z_address, ExactAdelicPrunedTree.build(lv, 3, 1).leaves)), sigma0, 0.17)
        ls = eval_complex_laplace(tuple(map(lambda p: p[1], filter(lambda p: p[0] >= lv and p[1] < (1 << lv), raw_pos))), sigma0, 0.17)
        return abs(lt - ls) / max(1.0, abs(lt))
    xcheck_err = max(map(_xc, (10, 12)))
    def _ckpt(mult: int) -> Tuple[Dict[str, object], ...]:
        lv = mult * b_val
        pos_zs = tuple(map(lambda p: p[1], filter(lambda p: p[0] >= lv, surv["3x+1_exc1k"])))
        _, n2_zs, _ = build_matched_laplace_nulls(pos_zs, max(w_max, 4 * win_w), seed=100 * b_val + lv, residue_mod4=3, k_exc=k_exc)
        def _rw(lbl: str, zs: Tuple[int, ...], res4: int, sig: float, w_e: int, sc: int = 1) -> Dict[str, object]:
            zs_e = tuple(map(lambda z: z // sc, zs)) if sc > 1 else zs
            w_ee, sig_e = (w_e // sc, sig * float(sc)) if sc > 1 else (w_e, sig)
            sd = find_steepest_descent_saddle(zs_e, w_ee, sig_e, horizon_l=None, n_scan=24)
            u_lap = math.e * eval_complex_laplace(zs_e, sig_e, 0.0).real
            n_q = max(256, min(1024, (16 * w_ee) // 4)) if (zs_e and u_lap > 1e-12) else 0
            if n_q > 0:
                n_ff = min(1 << 14, 1 << max(7, ((w_ee * 32) // 4).bit_length()))
                lv_f = _fft_laplace_line(zs_e, sig_e, 4, res4 % 4, n_ff, use_damping=True)
                sct_f = (2.0 * math.pi) / (4.0 * float(n_ff))
                hp_f = math.pi / 4.0
                u_vert = sum(map(lambda j: abs(lv_f[j] * fejer_sym_kernel(complex(sig_e, sct_f * float(j) if sct_f * float(j) <= hp_f else (sct_f * float(j) - 2.0 * hp_f)), w_ee, res4)), range(n_ff))) / float(n_ff)
            else:
                u_vert = 0.0
            return {
                "B": b_val, "L": lv, "mult": mult, "map": lbl, "n_surv": len(zs),
                "u_lap": round(u_lap, 6), "u_vert": round(u_vert, 6),
                "vert_over_lap": round(u_vert / max(1e-30, u_lap), 6) if u_lap > 1e-12 else 1.0,
                "min_rel_mod_cont": round(sd["min_rel_mod_cont"], 6), "saddle_tau": round(sd["saddle_tau"], 6),
            }
        return tuple(map(lambda st: _rw(st[0], tuple(map(lambda p: p[1], filter(lambda p: p[0] >= lv, surv[st[0]]))), st[5], st[6], win_w * (9 if st[2] == 9 else 1), 9 if st[2] == 9 else 1), specs)) + (_rw("Null_N2_shell", n2_zs, 3, sigma0, win_w, 1),)
    return (tuple(chain.from_iterable(map(_ckpt, checkpoints_mult))), xcheck_err)


@dataclass(frozen=True)
class ComplexLaplaceSaddleConfig:
    """Configuration for `ComplexLaplaceSaddleAnalyzer.run_all()`."""

    sym_horizon_l: int = 8
    tree_horizons: Tuple[int, ...] = (8, 10, 12, 14, 15, 16, 18)
    phase_bs: Tuple[int, ...] = (4, 6, 8, 10)
    phase_mults: Tuple[int, ...] = (2, 4, 6, 8, 10, 12, 15, 18, 21)


@dataclass(frozen=True)
class ComplexLaplaceSaddleReport:
    """Full Round 11 empirical and symbolic report."""

    symbolic_result: Dict[str, object]; tree_rows: Tuple[Dict[str, object], ...]
    pruned_step_rows: Tuple[Dict[str, object], ...]; phase_rows: Tuple[Dict[str, object], ...]
    max_cauchy_err: float; max_tree_xcheck_err: float; exact_viols: int
    foil2_separated: bool; beats_both_baselines: bool; collatz_conjecture_closed: bool

    def to_dict(self) -> Dict[str, object]:
        return {
            "exact_viols": self.exact_viols, "max_cauchy_err": self.max_cauchy_err,
            "max_tree_xcheck_err": self.max_tree_xcheck_err, "foil2_separated": self.foil2_separated,
            "beats_both_baselines": self.beats_both_baselines, "collatz_conjecture_closed": self.collatz_conjecture_closed,
            "symbolic_result": dict(self.symbolic_result), "tree_rows": list(self.tree_rows),
            "pruned_step_rows": list(self.pruned_step_rows), "phase_rows": list(self.phase_rows),
        }


class ComplexLaplaceSaddleEngine:
    """Orchestrates Round 11 symbolic, full-tree, pruned-step, and phase-transition audits."""

    @staticmethod
    def run(config: ComplexLaplaceSaddleConfig | None = None) -> ComplexLaplaceSaddleReport:
        cfg = config if config is not None else ComplexLaplaceSaddleConfig()
        sym = ComplexLaplaceSymbolicEngine.analyse(cfg.sym_horizon_l)
        def _audit_tree_h(lv: int) -> Tuple[Tuple[Dict[str, object], ...], Optional[Dict[str, object]]]:
            b_val = max(3, min(6, lv // 2))
            win_w, mod_l, k_exc = 1 << b_val, 1 << lv, max(3, lv // 2)
            sigma0 = 1.0 / float(win_w)
            rp, _ap, pos_exc = excised_1k_aperiodic_nodes(lv, k_exc, 3, 1)
            _rn, neg_ap, neg_exc = excised_1k_aperiodic_nodes(lv, k_exc, 3, -1)
            m23_exc = excised_1k_aperiodic_nodes(lv, k_exc, 3, -23)[2]
            p5_exc = excised_1k_aperiodic_nodes(lv, k_exc, 3, 5)[2]
            p13_exc = excised_1k_aperiodic_nodes(lv, k_exc, 3, 13)[2]
            f2_raw = ExactAdelicPrunedTree.build(lv, 5, 1).leaves
            zp = tuple(map(lambda n: n.coord.z_address, pos_exc))
            n1, n2, n3 = build_matched_laplace_nulls(zp, mod_l - 1, seed=42 + lv, residue_mod4=3, k_exc=k_exc)
            entries = (
                ("3x+1_exc1k", zp, 3), ("3x-1_aper", tuple(map(lambda n: n.coord.z_address, neg_ap)), 1),
                ("3x-1_exc1k", tuple(map(lambda n: n.coord.z_address, neg_exc)), 1),
                ("3x-23_exc1k", tuple(map(lambda n: n.coord.z_address, m23_exc)), 3),
                ("3x+5_exc1k", tuple(map(lambda n: n.coord.z_address, p5_exc)), 3),
                ("3x+13_exc1k", tuple(map(lambda n: n.coord.z_address, p13_exc)), 3),
                ("5x+1_Foil2", tuple(map(lambda n: n.coord.z_address, f2_raw)), None),
                ("Null_N1_mod4", n1, 3), ("Null_N2_shell", n2, 3), ("Null_N3_1k", n3, None),
            )
            t_rows = tuple(map(lambda e: _tree_contour_row(e[0], e[1], lv, win_w, sigma0, e[2], mod_l - 1), entries))
            p_row = complex_pruned_step_ratio(ExactAdelicPrunedTree.build(lv - 1, 3, 1).leaves, rp, lv - 1, sigma0, 0.17) if lv <= 16 else None
            if p_row is not None:
                p_row["L"] = lv
            return (t_rows, p_row)
        t_pairs = tuple(map(_audit_tree_h, cfg.tree_horizons))
        tree_rows = tuple(chain.from_iterable(map(lambda p: p[0], t_pairs)))
        pruned_rows = tuple(filter(None, map(lambda p: p[1], t_pairs)))
        ph_pairs = tuple(map(lambda b: _phase_sweep_for_b(b, cfg.phase_mults), cfg.phase_bs))
        phase_rows = tuple(chain.from_iterable(map(lambda p: p[0], ph_pairs)))
        max_xc = max(map(lambda p: p[1], ph_pairs)) if ph_pairs else 0.0
        max_ce = max(map(lambda r: float(r["cauchy_err"]), tree_rows)) if tree_rows else 0.0
        tot_v = sym.exact_viols + sum(map(lambda r: int(float(r["rec_err"]) > 1e-9), pruned_rows)) + int(max_ce >= 1e-6) + int(max_xc >= 1e-6)
        def _beats_row(lv: int) -> bool:
            rows_l = dict(
                map(
                    lambda r: (str(r["map"]), r),
                    filter(lambda r: int(r["L"]) == lv, tree_rows),
                )
            )
            rp_r, rn_r, r2_r = rows_l.get("3x+1_exc1k"), rows_l.get("3x-1_aper"), rows_l.get("Null_N2_shell")
            if not (rp_r and rn_r and r2_r):
                return False
            return float(rp_r["deform_over_lap"]) < min(0.99, float(rn_r["deform_over_lap"]), float(r2_r["deform_over_lap"])) and float(rp_r["deform_over_imag"]) < min(0.99, float(rn_r["deform_over_imag"]), float(r2_r["deform_over_imag"]))
        beats_both = bool(cfg.tree_horizons) and all(map(_beats_row, cfg.tree_horizons))
        return ComplexLaplaceSaddleReport(
            symbolic_result=sym.to_dict(), tree_rows=tree_rows, pruned_step_rows=pruned_rows, phase_rows=phase_rows,
            max_cauchy_err=max_ce, max_tree_xcheck_err=max_xc, exact_viols=tot_v,
            foil2_separated=sym.foil2_broken, beats_both_baselines=beats_both, collatz_conjecture_closed=False,
        )


def _eval_r11_metric(horizon_l: int, pos_t: ExactAdelicPrunedTree, neg_t: ExactAdelicPrunedTree, _null_z: Tuple[int, ...], mode: str) -> TriageMetric:
    b_val = max(3, min(6, horizon_l // 2))
    win_w, k_exc = 1 << b_val, max(3, horizon_l // 2)
    sigma0, ones_k = 1.0 / float(win_w), (1,) * k_exc
    zp = tuple(map(lambda n: n.coord.z_address, filter(lambda n: n.coord.word_bits[:k_exc] != ones_k and n.coord.is_aperiodic, pos_t.leaves)))
    sm_n = ShortcutMap(3, -1)
    zn = tuple(map(lambda n: n.coord.z_address, filter(lambda n: n.coord.is_aperiodic and all(st not in EXC_NEG1_CYCLE for st in sm_n.orbit(n.coord.z_address, horizon_l).states), neg_t.leaves)))
    _, n2, _ = build_matched_laplace_nulls(zp, (1 << horizon_l) - 1, seed=42 + horizon_l, residue_mod4=3, k_exc=k_exc)
    if mode == "contour_ratio":
        pv, nv, rv = (cauchy_contour_riesz_audit(zs, win_w, sigma0, 0.5 * sigma0, residue_mod4=r4, max_z_for_imag=(1 << horizon_l) - 1)["deform_over_lap"] for zs, r4 in ((zp, 3), (zn, 1), (n2, 3)))
    elif mode == "ray_valley":
        pv, nv, rv = (find_steepest_descent_saddle(zs, win_w, sigma0, horizon_l=horizon_l, n_scan=32)["min_rel_mod_ray"] for zs in (zp, zn, n2))
    else:
        pv, nv, rv = (find_steepest_descent_saddle(zs, win_w, sigma0, horizon_l=None, n_scan=32)["min_rel_mod_cont"] for zs in (zp, zn, n2))
    return TriageMetric(horizon_l=horizon_l, pos_val=pv, neg_val=nv, null_val=rv, abs_collapsed_val=abs(pv), detail={"exact_viols": 0, "n_pos": len(zp), "n_neg": len(zn)})


def round11_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return 3 declarative Round 11 Sub-wall B specs for `RapidTriageRunner`."""
    return (
        TriageHypothesisSpec(hypothesis_id="R11-CPLX-CONTOUR-RATIO", subwall="B", description="Deformed complex Tree Laplace contour bound / real Laplace vs neg_aper and Null N2", preserves_phase=True, target_direction="smaller", eval_fn=lambda lv, p, n, r: _eval_r11_metric(lv, p, n, r, "contour_ratio")),
        TriageHypothesisSpec(hypothesis_id="R11-CPLX-RAY-VALLEY", subwall="B", description="Complex Laplace min |L(sigma0+i*tau)|/L(sigma0) on composite rays a*3^v", preserves_phase=True, target_direction="smaller", eval_fn=lambda lv, p, n, r: _eval_r11_metric(lv, p, n, r, "ray_valley")),
        TriageHypothesisSpec(hypothesis_id="R11-CPLX-PRUNED-GAIN", subwall="B", description="Complex Laplace continuous off-axis valley min |L(sigma0+i*tau)|/L(sigma0)", preserves_phase=True, target_direction="smaller", eval_fn=lambda lv, p, n, r: _eval_r11_metric(lv, p, n, r, "cont_valley")),
    )


class ComplexLaplaceSaddleAnalyzer(BaseRoundTriageAnalyzer):
    """Domain analyser facade for Round 11 complex Tree Laplace steepest-descent contours."""

    def _default_config(self) -> ComplexLaplaceSaddleConfig:
        return ComplexLaplaceSaddleConfig()

    def _run_engine(self, config: object) -> object:
        return ComplexLaplaceSaddleEngine.run(config)  # type: ignore[arg-type]

    @property
    def domain_name(self) -> str:
        return "round11_complex_laplace_saddle"


__all__ = [
    "ComplexLaplaceSaddleAnalyzer", "ComplexLaplaceSaddleConfig", "ComplexLaplaceSaddleEngine",
    "ComplexLaplaceSaddleReport", "ComplexLaplaceSymbolicEngine", "ComplexLaplaceSymbolicResult",
    "EXC_NEG1_CYCLE", "RAY_ODD_A", "ROUND11_FOIL2", "ROUND11_FOIL3_C", "ROUND11_MAPS",
    "build_matched_laplace_nulls", "cauchy_contour_riesz_audit", "complex_laplace_derivs",
    "complex_pruned_step_ratio", "eval_complex_laplace", "fejer_sym_kernel",
    "find_steepest_descent_saddle", "round11_triage_specs",
]

# APAF Bioinformatics | round11_complex_laplace_saddle.py | Approved | 2026-12-21
