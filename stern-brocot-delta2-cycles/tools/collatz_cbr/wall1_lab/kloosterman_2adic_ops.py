"""Exact and FFT-accelerated mod-2^L Kloosterman, Salie, and cyclotomic primitives.

Provides Dirichlet characters mod 8 (`chi_minus4`, `chi_8`, `chi_minus8`), exact and
`radix2_fft`-accelerated Kloosterman/Salie sums `|Z|^{-1} sum_{z in Z} chi(z) e((a z + b z^{-1}) / 2^L)`,
exact `50/50` Re/Im Parseval equipartition checks (`K2`), Plancherel window pairing,
spike-deflation metrics (`a + b` odd vs. even, composite `3^v` rays, diagonal `a = b`),
`mod 16` histogram-matched random odd controls, and exact `Q[x] / (x^{2^{L-1}} + 1)`
cyclotomic verification with `DomainMatrix(QQ)` / stdlib exact rank audits.
"""

from __future__ import annotations

import cmath
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
import math
import random
from typing import Dict, Sequence, Tuple

from .covering_system_ops import build_strict_ballot_and_stopping_system
from .domain_base import rref_rank_mod_or_frac
from .fourier_2adic import radix2_fft
from .symbolic import HAS_SYMPY

if HAS_SYMPY:
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix
else:  # pragma: no cover - verified via dual-interpreter runs
    QQ = DomainMatrix = None

__all__ = (
    "chi_8",
    "chi_minus4",
    "chi_minus8",
    "kloosterman_a_spectrum_fft",
    "kloosterman_diagonal_eval",
    "kloosterman_eval_pair",
    "kloosterman_plancherel_window_pairing",
    "kloosterman_spike_deflation_metrics",
    "sample_mod16_ballot_random",
    "verify_cyclotomic_kloosterman_exact",
    "verify_kloosterman_5050_equipartition",
)

_CHAR_MODES: Tuple[str, ...] = ("trivial", "chi_minus4", "chi_8", "chi_minus8")
_RAY_ODD_A: Tuple[int, ...] = (1, 5, 7)
_K1_CS: Tuple[int, ...] = (-1, 5, 13, 17, -23, 9, 27)


def chi_minus4(z_val: int) -> int:
    """Return quadratic character `chi_{-4}(z)` for odd `z` (`+1` on `1 mod 4`, `-1` on `3 mod 4`)."""
    return 1 if (z_val & 3) == 1 else -1


def chi_8(z_val: int) -> int:
    """Return Kronecker symbol `(2 / z)` for odd `z` (`+1` on `1, 7 mod 8`, `-1` on `3, 5 mod 8`)."""
    return 1 if (z_val & 7) in (1, 7) else -1


def chi_minus8(z_val: int) -> int:
    """Return quadratic character `chi_{-8}(z) = chi_{-4}(z) * chi_8(z)` for odd `z`."""
    return chi_minus4(z_val) * chi_8(z_val)


def _eval_char(z_val: int, char_mode: str) -> int:
    if char_mode == "trivial":
        return 1
    if char_mode == "chi_minus4":
        return chi_minus4(z_val)
    if char_mode == "chi_8":
        return chi_8(z_val)
    if char_mode == "chi_minus8":
        return chi_minus8(z_val)
    raise ValueError(f"Unknown char_mode: {char_mode!r}; expected one of {_CHAR_MODES}")


def _unit_phase(num_val: int, mod_l: int) -> complex:
    return cmath.rect(1.0, (2.0 * math.pi * float(num_val % mod_l)) / float(mod_l))


def kloosterman_eval_pair(
    z_vals: Sequence[int],
    a_freq: int,
    b_freq: int,
    horizon_l: int,
    char_mode: str = "trivial",
) -> complex:
    """Evaluate `|Z|^{-1} sum_{z in Z} chi(z) e((a z + b z^{-1}) / 2^L)` directly."""
    if not z_vals:
        return 0.0j
    mod_l = 1 << horizon_l
    a_m, b_m = a_freq % mod_l, b_freq % mod_l

    def _term(z_raw: int) -> complex:
        z_m = z_raw % mod_l
        inv_z = pow(z_m, -1, mod_l)
        return float(_eval_char(z_m, char_mode)) * _unit_phase(a_m * z_m + b_m * inv_z, mod_l)

    return sum(map(_term, z_vals), 0.0j) / float(len(z_vals))


def kloosterman_a_spectrum_fft(
    z_vals: Sequence[int],
    b_freq: int,
    horizon_l: int,
    char_mode: str = "trivial",
) -> Tuple[complex, ...]:
    """Evaluate full length-`2^L` spectrum `S_L(a, b; chi)` for all `a` via one `radix2_fft`."""
    mod_l = 1 << horizon_l
    if not z_vals:
        return (0.0j,) * mod_l
    b_m = b_freq % mod_l
    buf = [0.0j] * mod_l

    def _put(acc: list, z_raw: int) -> list:
        z_m = z_raw % mod_l
        inv_z = pow(z_m, -1, mod_l)
        acc[z_m] += float(_eval_char(z_m, char_mode)) * _unit_phase(b_m * inv_z, mod_l)
        return acc

    vec = reduce(_put, z_vals, buf)
    inv_n = 1.0 / float(len(z_vals))
    return tuple(map(lambda v: v * inv_n, radix2_fft(vec)))


def kloosterman_diagonal_eval(
    z_vals: Sequence[int],
    a_freq: int,
    horizon_l: int,
    anti: bool = False,
    char_mode: str = "trivial",
) -> complex:
    """Evaluate diagonal (`b = a`) or anti-diagonal (`b = -a`) Kloosterman/Salie sum."""
    b_freq = (-a_freq) if anti else a_freq
    return kloosterman_eval_pair(z_vals, a_freq, b_freq, horizon_l, char_mode=char_mode)


def _diag_spectrum_fft(
    z_vals: Sequence[int],
    horizon_l: int,
    char_mode: str = "trivial",
) -> Tuple[complex, ...]:
    mod_l = 1 << horizon_l
    if not z_vals:
        return (0.0j,) * mod_l
    buf = [0.0j] * mod_l

    def _put(acc: list, z_raw: int) -> list:
        z_m = z_raw % mod_l
        idx = (z_m + pow(z_m, -1, mod_l)) % mod_l
        acc[idx] += float(_eval_char(z_m, char_mode))
        return acc

    inv_n = 1.0 / float(len(z_vals))
    return tuple(map(lambda v: v * inv_n, radix2_fft(reduce(_put, z_vals, buf))))


def _re_im_balance(vals: Sequence[complex], tol: float = 1e-8) -> Tuple[float, float, int]:
    re_e = sum(map(lambda v: v.real * v.real, vals))
    im_e = sum(map(lambda v: v.imag * v.imag, vals))
    tot = re_e + im_e
    if tot <= 1e-18:
        return (0.5, 0.5, 0)
    viol = 0 if abs(re_e - im_e) <= tol * max(1.0, tot) else 1
    return (re_e / tot, im_e / tot, viol)


def verify_kloosterman_5050_equipartition(
    z_vals: Sequence[int],
    b_freq: int,
    horizon_l: int,
    char_mode: str = "trivial",
) -> Dict[str, object]:
    """Verify `K2` exact `50/50` Re/Im Parseval equipartition on `a`-, `b`-, and `a = b` slices."""
    mod_l = 1 << horizon_l
    spec_a = kloosterman_a_spectrum_fft(z_vals, b_freq, horizon_l, char_mode=char_mode)
    re_all, im_all, v_all = _re_im_balance(spec_a)
    _re_o, _im_o, v_odd = _re_im_balance(spec_a[1::2])
    _re_e, _im_e, v_even = _re_im_balance(spec_a[0::2])
    inv_z_vals = tuple(map(lambda z: pow(z % mod_l, -1, mod_l), z_vals))
    spec_b = kloosterman_a_spectrum_fft(inv_z_vals, b_freq, horizon_l, char_mode=char_mode)
    re_b, im_b, v_b = _re_im_balance(spec_b)
    v_diag = 0
    re_d, im_d = 0.5, 0.5
    if horizon_l >= 4:
        spec_d = _diag_spectrum_fft(z_vals, horizon_l, char_mode=char_mode)
        re_d, im_d, v_diag = _re_im_balance(spec_d)
    tot_v = v_all + v_odd + v_even + v_b + v_diag
    return {
        "horizon_l": horizon_l,
        "char_mode": char_mode,
        "re_share": re_all,
        "im_share": im_all,
        "b_re_share": re_b,
        "b_im_share": im_b,
        "diag_re_share": re_d,
        "diag_im_share": im_d,
        "parseval_5050_viols": tot_v,
    }


@lru_cache(maxsize=16)
def _cached_odd_window_fft(horizon_l: int) -> Tuple[complex, ...]:
    mod_l = 1 << horizon_l
    w_lim = 1 << (horizon_l // 2)
    vec = tuple(map(lambda z: 1.0 + 0.0j if (0 < z < w_lim and (z & 1) == 1) else 0.0j, range(mod_l)))
    return radix2_fft(vec)


def kloosterman_plancherel_window_pairing(
    z_vals: Sequence[int],
    b_freq: int,
    horizon_l: int,
    char_mode: str = "trivial",
    spec_a: Sequence[complex] | None = None,
) -> Dict[str, object]:
    """Verify exact Plancherel pairing between `S_L(a, b; chi)` and `1_{0 < z < W, z odd}`."""
    mod_l = 1 << horizon_l
    w_lim = 1 << (horizon_l // 2)
    if not z_vals:
        return {"cxl_ratio": 0.0, "plancherel_viols": 0, "lhs_val": 0.0j}
    s_hat = tuple(spec_a) if spec_a is not None else kloosterman_a_spectrum_fft(z_vals, b_freq, horizon_l, char_mode=char_mode)
    w_hat = _cached_odd_window_fft(horizon_l)
    b_m = b_freq % mod_l

    def _lhs_term(z_raw: int) -> complex:
        z_m = z_raw % mod_l
        if 0 < z_m < w_lim and (z_m & 1) == 1:
            return float(_eval_char(z_m, char_mode)) * _unit_phase(b_m * pow(z_m, -1, mod_l), mod_l)
        return 0.0j

    lhs = sum(map(_lhs_term, z_vals), 0.0j)
    # Since radix2_fft uses +2*pi*i, sum_a W_hat[-a] * S_hat[a] = (N / |Z|) * sum_z W(z) chi(z) e(b z^{-1}/N).
    terms = tuple(map(lambda a: w_hat[(-a) % mod_l] * s_hat[a], range(mod_l)))
    rhs = (float(len(z_vals)) / float(mod_l)) * sum(terms, 0.0j)
    viol = 0 if (abs(rhs.real - lhs.real) < 1e-6 and abs(rhs.imag - lhs.imag) < 1e-6) else 1
    non0 = terms[1:]
    den = sum(map(abs, non0))
    cxl = (abs(sum(non0, 0.0j)) / den) if den > 1e-12 else 0.0
    return {"cxl_ratio": cxl, "plancherel_viols": viol, "lhs_val": lhs}


def kloosterman_spike_deflation_metrics(
    z_vals: Sequence[int],
    horizon_l: int,
    c_rescale: int = 1,
    char_mode: str = "trivial",
    lin_odd_peak_override: float | None = None,
) -> Dict[str, float]:
    """Compute odd-`a` Kloosterman/Salie deflation, composite-ray, diagonal, and Plancherel metrics."""
    if not z_vals:
        return {
            "lin_odd_peak": 0.0, "odd_sum_peak": 0.0, "even_sum_peak": 0.0,
            "odd_deflation_ratio": 0.0, "ray_abs_mean": 0.0, "ray_re_mean": 0.0,
            "ray_im_mean": 0.0, "diag_abs_mean": 0.0, "diag_im_mean": 0.0,
            "plancherel_cxl": 0.0, "plancherel_viols": 0.0,
        }
    mod_l = 1 << horizon_l
    m0 = max(2, int(horizon_l * 0.6309297535714575))
    inv_c = pow(c_rescale % mod_l, -1, mod_l)
    c_m = c_rescale % mod_l
    if lin_odd_peak_override is not None:
        lin_peak = float(lin_odd_peak_override)
    else:
        spec_0 = kloosterman_a_spectrum_fft(z_vals, 0, horizon_l, char_mode=char_mode)
        lin_peak = max(map(abs, spec_0[1::2]))
    b_odd_val = (2 * (3 ** max(0, m0 - 2)) * c_m) % mod_l
    b_even_val = ((3 ** max(0, m0 - 2)) * c_m) % mod_l
    spec_odd_b = kloosterman_a_spectrum_fft(z_vals, b_odd_val, horizon_l, char_mode=char_mode)
    odd_sum_peak = max(map(abs, spec_odd_b[1::2]))
    spec_even_b = kloosterman_a_spectrum_fft(z_vals, b_even_val, horizon_l, char_mode=char_mode)
    even_sum_peak = max(map(abs, spec_even_b[1::2]))
    planch = kloosterman_plancherel_window_pairing(z_vals, b_odd_val, horizon_l, char_mode=char_mode, spec_a=spec_odd_b)

    def _ray_val(av: Tuple[int, int]) -> complex:
        a_0, v_e = av
        p3 = 3 ** v_e
        a_f = (a_0 * p3 * inv_c) % mod_l
        b_f = (2 * p3 * c_m) % mod_l
        return kloosterman_eval_pair(z_vals, a_f, b_f, horizon_l, char_mode=char_mode)

    rays = tuple(map(_ray_val, product(_RAY_ODD_A, (0, 1, 2, 3))))
    n_r = float(len(rays))

    def _diag_val(av: Tuple[int, int]) -> complex:
        a_0, v_e = av
        p3 = 3 ** v_e
        return kloosterman_eval_pair(z_vals, (a_0 * p3 * inv_c) % mod_l, (a_0 * p3 * c_m) % mod_l, horizon_l, char_mode=char_mode)

    diags = tuple(map(_diag_val, product(_RAY_ODD_A, (0, 1, 2))))
    n_d = float(len(diags))
    return {
        "lin_odd_peak": lin_peak,
        "odd_sum_peak": odd_sum_peak,
        "even_sum_peak": even_sum_peak,
        "odd_deflation_ratio": odd_sum_peak / max(lin_peak, 1e-15),
        "ray_abs_mean": sum(map(abs, rays)) / n_r,
        "ray_re_mean": sum(map(lambda v: v.real, rays)) / n_r,
        "ray_im_mean": sum(map(lambda v: v.imag, rays)) / n_r,
        "diag_abs_mean": sum(map(abs, diags)) / n_d,
        "diag_im_mean": sum(map(lambda v: v.imag, diags)) / n_d,
        "plancherel_cxl": float(planch["cxl_ratio"]),
        "plancherel_viols": float(planch["plancherel_viols"]),
    }


def sample_mod16_ballot_random(ref_z: Sequence[int], horizon_l: int, seed: int) -> Tuple[int, ...]:
    """Sample a random odd subset matching `ref_z`'s exact cardinality and `mod 16` histogram."""
    if not ref_z:
        return ()
    rng = random.Random(seed)
    mod_l = 1 << horizon_l
    hist = Counter(map(lambda z: z & 15, ref_z))

    def _draw_bucket(rv: Tuple[int, int]) -> Tuple[int, ...]:
        r_m, cnt = rv
        pool = list(range(r_m, mod_l, 16))
        if cnt >= len(pool):
            return tuple(pool)
        return tuple(rng.sample(pool, cnt))

    drawn = reduce(lambda acc, kv: acc + _draw_bucket(kv), sorted(hist.items()), ())
    return tuple(sorted(drawn))


def _cyclo_vec(exps: Sequence[int], weights: Sequence[int], horizon_l: int) -> Tuple[int, ...]:
    mod_l = 1 << horizon_l
    m_deg = mod_l >> 1
    buf = [0] * m_deg

    def _add(acc: list, ew: Tuple[int, int]) -> list:
        e_m = ew[0] % mod_l
        if e_m < m_deg:
            acc[e_m] += ew[1]
        else:
            acc[e_m - m_deg] -= ew[1]
        return acc

    return tuple(reduce(_add, zip(exps, weights), buf))


def _cyclo_sub(u: Tuple[int, ...], v: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(map(lambda ab: ab[0] - ab[1], zip(u, v)))


def _cyclo_scale(vec: Tuple[int, ...], s: int) -> Tuple[int, ...]:
    return tuple(map(lambda x: s * x, vec))


def _cyclo_eval(vec: Tuple[int, ...], horizon_l: int) -> complex:
    mod_l = 1 << horizon_l
    return sum(map(lambda jv: complex(jv[1]) * _unit_phase(jv[0], mod_l), enumerate(vec)), 0.0j)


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


def verify_cyclotomic_kloosterman_exact(horizon_l: int = 7) -> Dict[str, object]:
    """Certify `K1`, `K2`, `K3`, FFT precision, and exact `Q`-ranks in `Q[x] / (x^{2^{L-1}} + 1)`."""
    eff_l = max(5, min(8, int(horizon_l)))
    mod_l = 1 << eff_l
    zp_raw: Tuple[int, ...] = build_strict_ballot_and_stopping_system(3, 1, eff_l, excise_poles=False)["raw_z"]  # type: ignore[assignment]
    zp_ap: Tuple[int, ...] = build_strict_ballot_and_stopping_system(3, 1, eff_l, excise_poles=True)["aper_z"]  # type: ignore[assignment]
    zn_ap: Tuple[int, ...] = build_strict_ballot_and_stopping_system(3, -1, eff_l, excise_poles=True)["aper_z"]  # type: ignore[assignment]
    chi_m4_viols = sum(map(lambda z: 0 if chi_minus4(z) == -1 else 1, zp_raw))
    half = mod_l >> 1
    k3_inv_viols = sum(
        map(lambda z: 0 if pow((z + half) % mod_l, -1, mod_l) == ((pow(z, -1, mod_l) + half) % mod_l) else 1, range(1, mod_l, 2))
    )
    z9_raw: Tuple[int, ...] = build_strict_ballot_and_stopping_system(3, 1, 9, excise_poles=False)["raw_z"]  # type: ignore[assignment]
    k3_free9_val = max(
        abs(kloosterman_eval_pair(z9_raw, 1, 2, 9, "trivial")),
        abs(kloosterman_eval_pair(z9_raw, 5, 6, 9, "chi_8")),
    )
    k3_free_viols = 0 if k3_free9_val < 1e-12 else 1

    def _cyc_sum(zs: Sequence[int], af: int, bf: int, cm: str) -> Tuple[int, ...]:
        exps = tuple(map(lambda z: af * z + bf * pow(z % mod_l, -1, mod_l), zs))
        wts = tuple(map(lambda z: _eval_char(z % mod_l, cm), zs))
        return _cyclo_vec(exps, wts, eff_l)

    ref_k = _cyc_sum(zp_raw, 5, 2, "trivial")
    ref_s = _cyc_sum(zp_raw, 5, 2, "chi_8")

    def _chk_c(c_val: int) -> int:
        zc: Tuple[int, ...] = build_strict_ballot_and_stopping_system(3, c_val, eff_l, excise_poles=False)["raw_z"]  # type: ignore[assignment]
        inv_c = pow(c_val % mod_l, -1, mod_l)
        af_c, bf_c = (5 * inv_c) % mod_l, (2 * c_val) % mod_l
        vk = 0 if _cyc_sum(zc, af_c, bf_c, "trivial") == ref_k else 1
        vs = 0 if _cyc_sum(zc, af_c, bf_c, "chi_8") == _cyclo_scale(ref_s, chi_8(c_val % mod_l)) else 1
        return vk + vs

    k1_viols = sum(map(_chk_c, _K1_CS))
    fft_k = kloosterman_a_spectrum_fft(zp_ap, 2, eff_l, "trivial")
    fft_s = kloosterman_a_spectrum_fft(zp_ap, 2, eff_l, "chi_8")
    cyc_k = _cyclo_eval(_cyc_sum(zp_ap, 5, 2, "trivial"), eff_l) / float(len(zp_ap))
    cyc_s = _cyclo_eval(_cyc_sum(zp_ap, 5, 2, "chi_8"), eff_l) / float(len(zp_ap))
    dir_k = kloosterman_eval_pair(zp_ap, 5, 2, eff_l, "trivial")
    dir_s = kloosterman_eval_pair(zp_ap, 5, 2, eff_l, "chi_8")
    max_err = max(abs(fft_k[5] - cyc_k), abs(fft_s[5] - cyc_s), abs(fft_k[5] - dir_k), abs(fft_s[5] - dir_s))

    def _ranks(v_rng: Tuple[int, ...]) -> Dict[str, Tuple[int, int]]:
        kp = tuple(map(lambda v: _cyc_sum(zp_ap, (5 * (3 ** v)) % mod_l, (2 * (3 ** v)) % mod_l, "trivial"), v_rng))
        kn = tuple(map(lambda v: _cyc_sum(zn_ap, (5 * (3 ** v)) % mod_l, (2 * (3 ** v)) % mod_l, "trivial"), v_rng))
        sp_v = tuple(map(lambda v: _cyc_sum(zp_ap, (5 * (3 ** v)) % mod_l, (2 * (3 ** v)) % mod_l, "chi_8"), v_rng))
        sn_v = tuple(map(lambda v: _cyc_sum(zn_ap, (5 * (3 ** v)) % mod_l, (2 * (3 ** v)) % mod_l, "chi_8"), v_rng))
        return {
            "K_pos": _rank_nullity_q(kp),
            "Delta_K": _rank_nullity_q(tuple(map(lambda ab: _cyclo_sub(ab[0], ab[1]), zip(kp, kn)))),
            "S_chi8_pos": _rank_nullity_q(sp_v),
            "Delta_S_chi8": _rank_nullity_q(tuple(map(lambda ab: _cyclo_sub(ab[0], ab[1]), zip(sp_v, sn_v)))),
        }

    return {
        "horizon_l": eff_l,
        "has_sympy": HAS_SYMPY,
        "chi_m4_viols": chi_m4_viols,
        "k1_rescale_viols": k1_viols,
        "k3_inv_viols": k3_inv_viols,
        "k3_free_viols": k3_free_viols,
        "max_cyclo_fft_err": max_err,
        "fft_err_viols": 0 if max_err < 1e-11 else 1,
        "ranks_v4": _ranks((0, 1, 2, 3)),
        "ranks_v6": _ranks((0, 1, 2, 3, 4, 5)),
    }

# APAF Bioinformatics | kloosterman_2adic_ops.py | Approved | 2026-12-22
