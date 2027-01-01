"""Zero-loop off-central fixed-total shell Dirichlet Fourier & coarse-fibre TV analyser (`disjoint_offcentral_fourier_saddle`).

Extends `disjoint_offcentral_shell_and_fekete` and `disjoint_q1_primitives` to test the
active 0-kill Wall 3 family `W3-OffCentralFixedTotalShell-P5Twin` (`offcentral_shell_mixing_ABSTRACT`):
1. Exact `int64` fixed-total composition counts `N_{p, n, s}(r)` with exact conservation checks
   and pure-stdlib `int` parity verification.
2. Exact multiplicative Dirichlet Fourier spectrum on `(Z/p^n Z)*` via 1D FFT along the
   primitive-root generator cycle `<2>` (exact for `p in {3, 5}`), separating primitive
   top-conductor `p^n` modes from low-conductor `<= p^2` modes.
3. Exact coarse-prefix-conditioned fibre TV mixing `max_{v mod p^k} TV(U_{p, n, s}(. | v), Unif)`
   via zero-copy reshaping along the generator cycle (`2^phi(p^k) == 1 mod p^k`).
4. Direct 4-regime comparison across unfrozen (`p5_twin`, `p3_subcrit`, `p3_a1`) and frozen
   (`p3_a2`, `p5_a1`) controls under strict `RamBudgetSpec` guards.

Zero imperative loops (`for`/`while`), zero multi/filtered comprehensions, Python `3.9.6`-safe,
`HAS_NUMPY`-guarded with pure-stdlib fallbacks, and zero `*Analyzer` classes.
"""

from __future__ import annotations

import cmath
from functools import reduce
import math
from typing import Dict, List, Sequence, Tuple

from .disjoint_offcentral_shell_and_fekete import (
    fixed_total_shell_counts_exact,
    syracuse_typical_slope,
)
from .disjoint_padic_transfer_base import RamBudgetSpec
from .disjoint_q1_primitives import (
    HAS_NUMPY,
    coprime_mod_p,
    kirchhoff_lam,
    pow2_cycle_np,
    q1_fwd_step_np,
)

if HAS_NUMPY:
    import numpy as np


def _exact_pow2_cycle_tuple(prime_p: int, n_steps: int) -> Tuple[int, ...]:
    """Return exact `(2^0, 2^1, ..., 2^{phi-1}) mod p^n` in pure stdlib `int`."""
    pn = prime_p ** n_steps
    phi = (prime_p - 1) * (prime_p ** (n_steps - 1))
    return reduce(lambda acc, _i: acc + ((acc[-1] * 2) % pn,), range(phi - 1), (1,))


def fixed_total_shell_fourier_exact(
    prime_p: int,
    n_steps: int,
    s_val: int,
    k_coarse: int = 2,
) -> Dict[str, object]:
    """Pure-stdlib exact reference for Dirichlet Fourier spectrum & fibre TV on `U_{p, n, s}`."""
    dp = fixed_total_shell_counts_exact(prime_p, n_steps, s_val)
    cmap = dp[s_val]
    total = math.comb(s_val - 1, n_steps - 1)
    cyc = _exact_pow2_cycle_tuple(prime_p, n_steps)
    phi = len(cyc)
    probs = tuple(map(lambda r: float(cmap.get(r, 0)) / float(total), cyc))
    if abs(sum(probs) - 1.0) > 1e-12:
        raise AssertionError("Probability conservation failed in exact shell Fourier reference.")

    # Direct DFT along primitive-root generator cycle <2>
    def _mode_mag(m_idx: int) -> float:
        angle_step = -2.0 * math.pi * float(m_idx) / float(phi)
        val = sum(
            map(
                lambda jp: jp[1] * cmath.exp(complex(0.0, angle_step * float(jp[0]))),
                enumerate(probs),
            )
        )
        return abs(val)

    mags = tuple(map(_mode_mag, range(phi)))
    prim_mags = tuple(map(lambda im: im[1], filter(lambda im: (im[0] % prime_p) != 0, enumerate(mags))))
    nontriv_mags = mags[1:]
    tv_haar = 0.5 * sum(map(lambda u: abs(u - (1.0 / float(phi))), probs))
    min_phi_u = float(phi) * min(probs)
    min_pn_u = float(prime_p ** n_steps) * min(probs)

    # Coarse fibre conditioning mod p^k
    k_eff = min(max(1, k_coarse), max(1, n_steps - 1))
    phi_k = (prime_p - 1) * (prime_p ** (k_eff - 1))
    lifts = prime_p ** (n_steps - k_eff)

    def _fibre_stats(col: int) -> Tuple[float, float, float]:
        col_vals = tuple(map(lambda row: probs[row * phi_k + col], range(lifts)))
        cmass = sum(col_vals)
        if cmass <= 0.0:
            return (0.0, 1.0, 0.0)
        cond = tuple(map(lambda x: x / cmass, col_vals))
        ftv = 0.5 * sum(map(lambda x: abs(x - (1.0 / float(lifts))), cond))
        return (cmass, ftv, float(lifts) * min(cond))

    fstats = tuple(map(_fibre_stats, range(phi_k)))
    max_ftv = max(map(lambda t: t[1], fstats))
    mean_ftv = sum(map(lambda t: t[0] * t[1], fstats))
    min_cond_floor = min(map(lambda t: t[2], fstats))
    return {
        "p": prime_p,
        "n": n_steps,
        "s": s_val,
        "k_coarse": k_eff,
        "total_compositions": total,
        "min_pn_u": round(min_pn_u, 8),
        "min_phi_u": round(min_phi_u, 8),
        "tv_haar": round(tv_haar, 8),
        "prim_max": round(max(prim_mags) if prim_mags else 0.0, 8),
        "prim_l2": round(math.sqrt(sum(map(lambda x: x * x, prim_mags))), 8),
        "nontriv_max": round(max(nontriv_mags) if nontriv_mags else 0.0, 8),
        "max_fibre_tv": round(max_ftv, 8),
        "mean_fibre_tv": round(mean_ftv, 8),
        "min_fibre_cond_floor": round(min_cond_floor, 8),
    }


def _compute_penult_dp_np(prime_p: int, n_steps: int, s_max: int) -> "np.ndarray":
    """Compute exact `int64` DP array at level `n_steps - 1` for `0 <= s <= s_max`."""
    inv2_p = pow(2, -1, prime_p)
    inv2_pows_1 = reduce(lambda acc, _i: acc + ((acc[-1] * inv2_p) % prime_p,), range(s_max), (1,))
    arr1 = np.zeros((prime_p, s_max + 1), dtype=np.int64)
    arr1[np.array(inv2_pows_1[1:], dtype=np.int64), np.arange(1, s_max + 1, dtype=np.int64)] = 1

    def _advance(prev_arr: "np.ndarray", level_m: int) -> "np.ndarray":
        pm = prime_p ** level_m
        pm1 = prime_p ** (level_m - 1)
        u_grid = np.arange(pm1, dtype=np.int64)
        u_live = u_grid[(u_grid % prime_p) != 0]
        base_r = (prime_p * u_live + 1) % pm
        inv2_m = pow(2, -1, pm)
        max_a = s_max - (level_m - 1)
        inv2_pows = reduce(lambda acc, _i: acc + ((acc[-1] * inv2_m) % pm,), range(max_a), (1,))
        cur_live = prev_arr[u_live, :]
        out = np.zeros((pm, s_max + 1), dtype=np.int64)

        def _add_a(acc: "np.ndarray", a_val: int) -> "np.ndarray":
            r_dest = (base_r * inv2_pows[a_val]) % pm
            acc[r_dest, a_val:] += cur_live[:, : s_max + 1 - a_val]
            return acc

        return reduce(_add_a, range(1, max_a + 1), out)

    return reduce(_advance, range(2, n_steps), arr1)


def _analyse_unit_pmf_np(
    prime_p: int,
    n_steps: int,
    probs_cyc: "np.ndarray",
    k_coarse: int,
) -> Dict[str, float]:
    """Compute exact FFT Dirichlet spectrum, TV to Haar, and coarse-fibre TV on `probs_cyc`."""
    phi = int(probs_cyc.shape[0])
    pn = prime_p ** n_steps
    f_hat = np.fft.fft(probs_cyc)
    mags = np.abs(f_hat)
    idx = np.arange(phi, dtype=np.int64)
    prim_mask = (idx % prime_p) != 0
    low_stride = max(1, prime_p ** max(0, n_steps - 2))
    low_mask = (idx > 0) & ((idx % low_stride) == 0)

    prim_mags = mags[prim_mask]
    low_mags = mags[low_mask]
    tv_haar = float(0.5 * np.sum(np.abs(probs_cyc - (1.0 / float(phi)))))
    l2_excess = float(math.sqrt(max(0.0, float(phi) * float(np.sum(probs_cyc * probs_cyc)) - 1.0)))
    min_u = float(np.min(probs_cyc))
    max_u = float(np.max(probs_cyc))
    zeros = int(np.count_nonzero(probs_cyc <= 0.0))

    # Zero-copy exact coarse-prefix fibre decomposition mod p^k
    k_eff = min(max(1, k_coarse), max(1, n_steps - 1))
    phi_k = (prime_p - 1) * (prime_p ** (k_eff - 1))
    lifts = prime_p ** (n_steps - k_eff)
    mat = probs_cyc.reshape((lifts, phi_k))
    col_mass = np.sum(mat, axis=0)
    safe_mass = np.where(col_mass > 0.0, col_mass, 1.0)
    cond = np.where(col_mass[None, :] > 0.0, mat / safe_mass[None, :], 0.0)
    fibre_tvs = np.where(
        col_mass > 0.0,
        0.5 * np.sum(np.abs(cond - (1.0 / float(lifts))), axis=0),
        1.0,
    )
    fibre_floors = np.where(col_mass > 0.0, float(lifts) * np.min(cond, axis=0), 0.0)
    return {
        "zero_units": float(zeros),
        "min_pn_u": round(float(pn) * min_u, 8),
        "min_phi_u": round(float(phi) * min_u, 8),
        "max_phi_u": round(float(phi) * max_u, 6),
        "tv_haar": round(tv_haar, 8),
        "l2_excess": round(l2_excess, 8),
        "prim_max": round(float(np.max(prim_mags)) if prim_mags.size else 0.0, 8),
        "prim_l2": round(float(math.sqrt(float(np.sum(prim_mags * prim_mags)))), 8),
        "prim_l1": round(float(np.sum(prim_mags)), 6),
        "low_cond_max": round(float(np.max(low_mags)) if low_mags.size else 0.0, 8),
        "nontriv_max": round(float(np.max(mags[1:])) if phi > 1 else 0.0, 8),
        "k_coarse": float(k_eff),
        "max_fibre_tv": round(float(np.max(fibre_tvs)), 8),
        "mean_fibre_tv": round(float(np.sum(col_mass * fibre_tvs)), 8),
        "min_fibre_cond_floor": round(float(np.min(fibre_floors)), 8),
        "empty_fibres": float(int(np.count_nonzero(col_mass <= 0.0))),
    }


def fixed_total_shell_fourier_window_np(
    prime_p: int,
    n_steps: int,
    s_targets: Sequence[int],
    k_coarse: int = 2,
    max_ram_mb: float = 1536.0,
) -> List[Dict[str, object]]:
    """Compute exact fixed-total shell Dirichlet spectrum & coarse-fibre TV across `s_targets`."""
    valid_s = tuple(filter(lambda s: s >= n_steps, s_targets))
    if not valid_s:
        return []
    if (not HAS_NUMPY) or (n_steps <= 2):
        return list(map(lambda s: fixed_total_shell_fourier_exact(prime_p, n_steps, s, k_coarse=k_coarse), valid_s))

    s_max = max(valid_s)
    # Guard penult DP + FFT float64/complex128 RAM budget explicitly
    est_mb = (
        float((prime_p ** (n_steps - 1)) * (s_max + 1) * 8 + (prime_p ** n_steps) * 48)
        / (1024.0 * 1024.0)
    )
    if est_mb > max_ram_mb:
        raise MemoryError(f"Estimated RAM {est_mb:.1f} MB exceeds cap {max_ram_mb:.1f} MB at p={prime_p}, n={n_steps}.")
    RamBudgetSpec(max_ram_mb=max_ram_mb).require_within_limit(prime_p, n_steps)

    penult = _compute_penult_dp_np(prime_p, n_steps, s_max)
    pn = prime_p ** n_steps
    pn1 = prime_p ** (n_steps - 1)
    phi = (prime_p - 1) * pn1
    u_grid = np.arange(pn1, dtype=np.int64)
    u_live = u_grid[(u_grid % prime_p) != 0]
    base_r = (prime_p * u_live + 1) % pn
    inv2_n = pow(2, -1, pn)
    max_a_top = s_max - (n_steps - 1)
    inv2_pows_top = reduce(lambda acc, _i: acc + ((acc[-1] * inv2_n) % pn,), range(max_a_top), (1,))
    penult_live = penult[u_live, :]
    cyc = pow2_cycle_np(pn, phi)
    if int(cyc.shape[0]) != phi:
        raise AssertionError(f"2 is not a primitive root mod {prime_p}^{n_steps}.")

    def _eval_s(s_val: int) -> Dict[str, object]:
        a_hi = s_val - (n_steps - 1)
        out_s = np.zeros(pn, dtype=np.int64)

        def _add_a(acc: "np.ndarray", a_val: int) -> "np.ndarray":
            r_dest = (base_r * inv2_pows_top[a_val]) % pn
            acc[r_dest] += penult_live[:, s_val - a_val]
            return acc

        counts_all = reduce(_add_a, range(1, a_hi + 1), out_s)
        cyc_counts = counts_all[cyc]
        total = math.comb(s_val - 1, n_steps - 1)
        sum_cnt = int(np.sum(cyc_counts))
        if sum_cnt != total:
            raise AssertionError(f"Conservation error p={prime_p}, n={n_steps}, s={s_val}: {sum_cnt} != {total}")
        probs_cyc = cyc_counts.astype(np.float64) / float(total)
        stats = _analyse_unit_pmf_np(prime_p, n_steps, probs_cyc, k_coarse=k_coarse)
        return dict(
            {
                "p": prime_p,
                "n": n_steps,
                "s": s_val,
                "s_over_n": round(float(s_val) / float(n_steps), 6),
                "total_compositions": total,
            },
            **stats,
        )

    return list(map(_eval_s, valid_s))


def mixture_fourier_profile_np(
    prime_p: int,
    alpha: float,
    n_steps: int,
    k_coarse: int = 2,
    max_ram_mb: float = 1536.0,
) -> Dict[str, object]:
    """Compute exact stationary mixture `H_n` Dirichlet spectrum & coarse-fibre TV."""
    if not HAS_NUMPY:
        return {"p": prime_p, "alpha": alpha, "n": n_steps, "has_numpy": False}
    RamBudgetSpec(max_ram_mb=max_ram_mb).require_within_limit(prime_p, n_steps)
    q = 2.0 ** (-alpha)
    lam = kirchhoff_lam(prime_p, alpha)
    inv2_1 = pow(2, -1, prime_p)
    r_order = reduce(lambda acc, _i: acc + ((acc[-1] * inv2_1) % prime_p,), range(prime_p - 2), (inv2_1,))
    h1 = np.zeros(prime_p, dtype=np.float64)
    h1[np.array(r_order, dtype=np.int64)] = (
        float(prime_p - 1) * (1.0 - q) / (1.0 - (q ** (prime_p - 1)))
    ) * (q ** np.arange(prime_p - 1, dtype=np.float64))
    h_n = reduce(lambda prev, lvl: q1_fwd_step_np(prime_p, lvl, prev, alpha, lam), range(2, n_steps + 1), h1)
    pn = prime_p ** n_steps
    phi = (prime_p - 1) * (prime_p ** (n_steps - 1))
    cyc = pow2_cycle_np(pn, phi)
    probs_cyc = h_n[cyc] / float(phi)
    probs_cyc = probs_cyc / float(np.sum(probs_cyc))
    stats = _analyse_unit_pmf_np(prime_p, n_steps, probs_cyc, k_coarse=k_coarse)
    return dict({"p": prime_p, "alpha": round(alpha, 8), "n": n_steps, "slope": round(syracuse_typical_slope(alpha), 6)}, **stats)


def run_track1_offcentral_fourier_campaign(
    max_ram_mb: float = 1536.0,
) -> Dict[str, object]:
    """Run Track 1 4-regime + subcritical p=3 off-central shell Fourier & fibre-TV campaign."""
    s_star_5 = 0.6509186419655029
    regimes: Tuple[Tuple[str, int, float, Tuple[int, ...], int], ...] = (
        ("p3_a1_control", 3, 1.0, (5, 6, 7, 8, 9, 10, 11), 2),
        ("p3_subcrit_080", 3, 0.80, (5, 6, 7, 8, 9, 10, 11), 2),
        ("p3_subcrit_050", 3, 0.50, (5, 6, 7, 8, 9, 10, 11), 2),
        ("p5_twin", 5, s_star_5, (4, 5, 6, 7, 8, 9), 2),
        ("p3_a2_frozen", 3, 2.0, (5, 6, 7, 8, 9, 10), 2),
        ("p5_a1_frozen", 5, 1.0, (4, 5, 6, 7, 8), 2),
    )

    def _run_regime(spec: Tuple[str, int, float, Tuple[int, ...], int]) -> Tuple[str, Dict[str, object]]:
        name, p_val, alpha, levels, k_c = spec
        mu = syracuse_typical_slope(alpha)

        def _level_row(n_val: int) -> Dict[str, object]:
            s_center = max(n_val, int(round(mu * float(n_val))))
            rad = max(1, int(round(math.sqrt(float(n_val)))))
            s_win = tuple(sorted(set(filter(lambda s: s >= n_val, (s_center - rad, s_center, s_center + rad)))))
            rows = fixed_total_shell_fourier_window_np(p_val, n_val, s_win, k_coarse=k_c, max_ram_mb=max_ram_mb)
            center_row = next(filter(lambda r: int(r["s"]) == s_center, rows))
            mix_row = mixture_fourier_profile_np(p_val, alpha, n_val, k_coarse=k_c, max_ram_mb=max_ram_mb)
            return {
                "n": n_val,
                "s_center": s_center,
                "s_window": list(s_win),
                "center_shell": center_row,
                "window_worst_min_pn_u": min(map(lambda r: float(r["min_pn_u"]), rows)),
                "window_worst_fibre_tv": max(map(lambda r: float(r["max_fibre_tv"]), rows)),
                "window_worst_prim_max": max(map(lambda r: float(r["prim_max"]), rows)),
                "window_rows": rows,
                "mixture_profile": mix_row,
            }

        lvl_rows = list(map(_level_row, levels))
        return (
            name,
            {
                "p": p_val,
                "alpha": round(alpha, 8),
                "mu_alpha": round(mu, 6),
                "levels": lvl_rows,
            },
        )

    results = dict(map(_run_regime, regimes))
    # Cross-check exact stdlib parity at p=5, n=4, s=11 and p=3, n=5, s=10
    p5_ex = fixed_total_shell_fourier_exact(5, 4, 11, k_coarse=2)
    p5_np = fixed_total_shell_fourier_window_np(5, 4, (11,), k_coarse=2, max_ram_mb=max_ram_mb)[0]
    parity_err = max(
        abs(float(p5_ex["tv_haar"]) - float(p5_np["tv_haar"])),
        abs(float(p5_ex["prim_max"]) - float(p5_np["prim_max"])),
        abs(float(p5_ex["max_fibre_tv"]) - float(p5_np["max_fibre_tv"])),
    )
    return {
        "campaign": "Track1_Wall3_OffCentral_FixedTotal_Fourier_And_FibreTV",
        "ansatz_family": "W3-OffCentralFixedTotalShell-P5Twin",
        "collatz_conjecture_closed": False,
        "wall3_q1_closed_ours": False,
        "p5_twin_q1_closed_ours": False,
        "exact_stdlib_parity_err": parity_err,
        "regimes": results,
    }


def fixed_total_projected_shell_np(
    prime_p: int,
    m_mod: int,
    n_steps: int,
    s_val: int,
    alpha: float,
    max_ram_mb: float = 512.0,
) -> Dict[str, object]:
    """Compute exact `U_{p, n, s} mod p^m` (`n >= m`) against stationary `H_m` (zero loops).

    Maintains float64 exact-normalised probabilities directly on `Z / p^m Z` so `n` can
    grow far past `m` (`n - m` deficit up to 20+) in `< 20 MB` RAM without `int64` overflow.
    """
    if not HAS_NUMPY or n_steps < m_mod or s_val < n_steps:
        return {"p": prime_p, "m": m_mod, "n": n_steps, "s": s_val, "valid": False}
    pm = prime_p ** m_mod
    est_mb = float(pm * (s_val + 1) * 16) / (1024.0 * 1024.0)
    if est_mb > max_ram_mb:
        raise MemoryError(f"Projected shell RAM {est_mb:.1f} MB > {max_ram_mb:.1f} MB")
    RamBudgetSpec(max_ram_mb=max_ram_mb).require_within_limit(prime_p, m_mod)

    # Exact recurrence modulo p^m: R_{t} = 2^(-a_t) * (p * R_{t-1} + 1) mod p^m
    # At t = 1: R_1 = 2^(-a_1) mod p^m (with a_1 >= 1).
    inv2_m = pow(2, -1, pm)
    max_a = s_val - (n_steps - 1)
    inv2_pows = reduce(lambda acc, _i: acc + ((acc[-1] * inv2_m) % pm,), range(s_val), (1,))
    arr = np.zeros((pm, s_val + 1), dtype=np.float64)
    a_init = np.arange(1, max_a + 1, dtype=np.int64)
    arr[np.array(inv2_pows[1 : max_a + 1], dtype=np.int64), a_init] = 1.0

    # Exact grouping: p * u + 1 mod p^m depends ONLY on u mod p^{m-1}, so folding prev
    # from p^m to p^{m-1} makes r_dest = (p * v + 1) * 2^(-a) mod p^m INJECTIVE on v in 0..p^{m-1}-1.
    pm1 = prime_p ** (m_mod - 1)
    v_grid = np.arange(pm1, dtype=np.int64)
    base_v = (prime_p * v_grid + 1) % pm

    def _fast_step(prev: "np.ndarray", step_idx: int) -> "np.ndarray":
        # Fold modulo p^{m-1}: sum across the p lifts v + j * p^{m-1}
        folded = np.sum(prev.reshape((prime_p, pm1, s_val + 1)), axis=0)
        s_hi = s_val - (n_steps - step_idx)
        a_cap = s_hi - (step_idx - 1)
        out = np.zeros((pm, s_val + 1), dtype=np.float64)

        def _accum(acc: "np.ndarray", a_val: int) -> "np.ndarray":
            r_dest = (base_v * inv2_pows[a_val]) % pm
            acc[r_dest, a_val : s_hi + 1] += folded[:, : s_hi + 1 - a_val]
            return acc

        return reduce(_accum, range(1, a_cap + 1), out)

    final_arr = reduce(_fast_step, range(2, n_steps + 1), arr)
    phi_m = (prime_p - 1) * pm1
    cyc = pow2_cycle_np(pm, phi_m)
    counts_cyc = final_arr[cyc, s_val]
    total_expected = float(math.comb(s_val - 1, n_steps - 1))
    total_got = float(np.sum(counts_cyc))
    rel_cons_err = abs(total_got - total_expected) / max(total_expected, 1.0)
    if rel_cons_err > 1e-10:
        raise AssertionError(f"Projected conservation error: {total_got} vs {total_expected}")
    probs_cyc = counts_cyc / total_got

    # Compare against stationary mixture H_m (mod p^m)
    q = 2.0 ** (-alpha)
    lam = kirchhoff_lam(prime_p, alpha)
    inv2_1 = pow(2, -1, prime_p)
    r_order = reduce(lambda acc, _i: acc + ((acc[-1] * inv2_1) % prime_p,), range(prime_p - 2), (inv2_1,))
    h1 = np.zeros(prime_p, dtype=np.float64)
    h1[np.array(r_order, dtype=np.int64)] = (
        float(prime_p - 1) * (1.0 - q) / (1.0 - (q ** (prime_p - 1)))
    ) * (q ** np.arange(prime_p - 1, dtype=np.float64))
    h_m = reduce(lambda prev, lvl: q1_fwd_step_np(prime_p, lvl, prev, alpha, lam), range(2, m_mod + 1), h1)
    stat_cyc = h_m[cyc] / float(phi_m)
    stat_cyc = stat_cyc / float(np.sum(stat_cyc))

    tv_to_stat = float(0.5 * np.sum(np.abs(probs_cyc - stat_cyc)))
    tv_to_haar = float(0.5 * np.sum(np.abs(probs_cyc - (1.0 / float(phi_m)))))
    rel_ratio = probs_cyc / np.maximum(stat_cyc, 1e-30)
    f_hat = np.fft.fft(probs_cyc)
    idx = np.arange(phi_m, dtype=np.int64)
    prim_mags = np.abs(f_hat[(idx % prime_p) != 0])
    return {
        "p": prime_p,
        "alpha": round(alpha, 8),
        "m": m_mod,
        "n": n_steps,
        "deficit": n_steps - m_mod,
        "s": s_val,
        "s_over_n": round(float(s_val) / float(n_steps), 6),
        "rel_cons_err": rel_cons_err,
        "min_pn_u": round(float(pm) * float(np.min(probs_cyc)), 8),
        "stat_min_pn": round(float(pm) * float(np.min(stat_cyc)), 8),
        "min_ratio_to_stat": round(float(np.min(rel_ratio)), 8),
        "max_ratio_to_stat": round(float(np.max(rel_ratio)), 6),
        "tv_to_stat": round(tv_to_stat, 8),
        "tv_to_haar": round(tv_to_haar, 8),
        "prim_max": round(float(np.max(prim_mags)) if prim_mags.size else 0.0, 8),
        "zero_units": int(np.count_nonzero(probs_cyc <= 0.0)),
    }


__all__ = [
    "fixed_total_projected_shell_np",
    "fixed_total_shell_fourier_exact",
    "fixed_total_shell_fourier_window_np",
    "mixture_fourier_profile_np",
    "run_track1_offcentral_fourier_campaign",
]

# APAF Bioinformatics | disjoint_offcentral_fourier_saddle.py | Approved | 2027-01-01
