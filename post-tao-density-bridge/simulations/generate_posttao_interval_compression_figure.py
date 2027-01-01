#!/usr/bin/env python3
"""
Loop-free, comprehension-free 300 DPI publication figure generator for Paper 4
(ODD_C_INTERVAL_COMPRESSION_AND_SEPARATED_CARRIES.tex and rStation Paper 4).

Every curve, threshold, fibre distribution, and witness is computed directly from
the exact mathematical definitions and theorems in PostTaoBridge:
  - PT #340: OddCIntervalCompressionBase, OddCIntervalCompressionCore
             (uniform-in-translate single-arc bijection & Cramer envelope)
  - PT #341: OddCIntervalCompressionCarryBase, OddCIntervalCompressionSuperCramerCore
             (separated base-4 carry TV = 0 vs. bit-2 overlap TV = 1/2,
              mod-3^k odd-c phase invariance, and U(n)/n -> 0)
  - PT #342: OddCIntervalCompressionNonAlignedBase, OddCIntervalCompressionNonAlignedCore
             (exact discrete extreme-point TV bound with ratio = 1 sharpness at
              R = 1 and R = L - 1 for c in {1, 5, 7}, smooth concave 4.0x
              M/L threshold reduction across s = 1..4, and m = 100 separation)

Scope notice:
  collatz_conjecture_closed = false
  unconditional_c_prime_gt_cramer_achieved = false
"""
from __future__ import annotations

import argparse
import functools
import math
import pathlib
from typing import Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
FIG_DIR = REPO_ROOT / "post-tao-density-bridge" / "docs" / "figures"
OUT_PATH = FIG_DIR / "fig_pt_3_interval_compression_separated_carries_and_bit2_wall.png"

# Okabe-Ito CVD-safe light publication palette
OI_BLUE = "#0072B2"
OI_ORANGE = "#D55E00"
OI_TEAL = "#009E73"
OI_GOLD = "#E69F00"
OI_PURPLE = "#CC79A7"
OI_SKY = "#56B4E9"
OI_SLATE = "#4A5568"
OI_BLACK = "#1A202C"

P0 = math.log(2.0) / math.log(3.0)
LOG2_3 = math.log(3.0) / math.log(2.0)
H2_P0 = -(P0 * math.log(P0) + (1.0 - P0) * math.log(1.0 - P0)) / math.log(2.0)
C_STAR = 1.0 - H2_P0


def _configure_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 8.9,
            "axes.titlesize": 9.8,
            "axes.titleweight": "bold",
            "axes.labelsize": 8.8,
            "xtick.labelsize": 7.9,
            "ytick.labelsize": 7.9,
            "legend.fontsize": 6.45,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.grid": True,
            "grid.alpha": 0.24,
            "grid.linestyle": "--",
            "figure.facecolor": "white",
            "axes.facecolor": "#FAFBFC",
            "savefig.dpi": 300,
            "savefig.facecolor": "white",
        }
    )


def _panel_tag(ax: plt.Axes, tag: str) -> None:
    ax.text(
        -0.13,
        1.055,
        tag,
        transform=ax.transAxes,
        fontsize=12.0,
        fontweight="bold",
        color=OI_BLACK,
        va="bottom",
        ha="left",
    )


def _u_collatz518(n: np.ndarray) -> np.ndarray:
    ln_n = np.log(n)
    return ln_n / np.log(200.0 * np.square(ln_n + 2.0))


def _exact_binomial_cramer_rate(n: int) -> float:
    k_min = math.ceil(n / LOG2_3)
    tail = sum(map(lambda k: math.comb(n, k), range(k_min, n + 1)))
    return -(math.log2(tail) - float(n)) / float(n)


def _shortcut_step_vec(c: int, xs: np.ndarray) -> np.ndarray:
    odd = (xs & 1) == 1
    return np.where(odd, (3 * xs + c) >> 1, xs >> 1)


def _orbit_c_vec(c: int, h: int, xs: np.ndarray) -> np.ndarray:
    return functools.reduce(lambda arr, _i: _shortcut_step_vec(c, arr), range(h), xs)


def _parity_code_vec(c: int, s: int, xs: np.ndarray) -> np.ndarray:
    def _advance(state: Tuple[np.ndarray, np.ndarray], bit_idx: int) -> Tuple[np.ndarray, np.ndarray]:
        cur, code = state
        nxt_code = code | ((cur & 1) << bit_idx)
        return (_shortcut_step_vec(c, cur), nxt_code)

    _, code = functools.reduce(_advance, range(s), (xs, np.zeros_like(xs)))
    return code


def _ballot_surviving_mask(c: int, n: int, xs: np.ndarray) -> np.ndarray:
    def _advance(
        state: Tuple[np.ndarray, np.ndarray, np.ndarray], step_idx: int
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        cur, odd_cnt, alive = state
        is_odd = cur & 1
        nxt_odd = odd_cnt + is_odd
        step = step_idx + 1
        # Exact slope-1 ballot check: odd_cnt >= step / log_2 3  <=>  3^odd_cnt >= 2^step
        # Using log comparison safe for step <= 20 where margin >= 1e-4
        k_req = math.ceil(step / LOG2_3)
        nxt_alive = alive & (nxt_odd >= k_req)
        return (_shortcut_step_vec(c, cur), nxt_odd, nxt_alive)

    _, _, alive = functools.reduce(
        _advance, range(n), (xs, np.zeros_like(xs), np.ones(xs.shape, dtype=bool))
    )
    return alive


def _tv_dist_uniform_codes(codes: np.ndarray, alphabet: int) -> float:
    counts = np.bincount(codes, minlength=alphabet).astype(np.float64)
    probs = counts / float(codes.size)
    return float(0.5 * np.sum(np.abs(probs - (1.0 / float(alphabet)))))


def _fibre_separated_tv(c: int, n: int, x0: int, k_bits: int) -> float:
    q = np.arange(1 << 4, dtype=np.int64)
    ys = np.int64(x0) + (q << n)
    orb = _orbit_c_vec(c, n, ys)
    low = orb & ((1 << k_bits) - 1)
    b4 = (orb >> 2) & 3
    joint = (low << 2) | b4
    return _tv_dist_uniform_codes(joint, 1 << (k_bits + 2))


def _fibre_bit2_overlap_tv(c: int, n: int, x0: int) -> float:
    q = np.arange(1 << 3, dtype=np.int64)
    ys = np.int64(x0) + (q << n)
    orb = _orbit_c_vec(c, n, ys)
    bit2 = (orb >> 2) & 1
    b4_low = ((orb >> 2) & 3) & 1
    joint = (bit2 << 1) | b4_low
    return _tv_dist_uniform_codes(joint, 4)


def _ballot_b4_vs_tv(c: int, n: int, s: int) -> float:
    xs = np.arange(1, 1 + (1 << n), dtype=np.int64)
    alive = _ballot_surviving_mask(c, n, xs)
    surv = xs[alive]
    orb = _orbit_c_vec(c, n, surv)
    b4 = (orb >> 2) & 3
    vs = _parity_code_vec(c, s, orb)
    joint = (b4 << s) | vs
    m_b4 = np.bincount(b4, minlength=4).astype(np.float64) / float(surv.size)
    p_joint = np.bincount(joint, minlength=(4 << s)).astype(np.float64) / float(surv.size)
    p_prod = np.repeat(m_b4, 1 << s) / float(1 << s)
    return float(0.5 * np.sum(np.abs(p_joint - p_prod)))


def _mod3k_max_fourier_bias(c: int, n: int, k_mod: int = 2) -> float:
    xs = np.arange(1, 1 + (1 << n), dtype=np.int64)
    # Match PT #341 / w141b surviving set (oddCount >= ceil(n / log2 3) >= 4 > k_mod),
    # where 3^(oddCount) annihilates x mod 3^k identically across all odd c with 3 nmid c.
    def _step_cnt(state: Tuple[np.ndarray, np.ndarray], _i: int) -> Tuple[np.ndarray, np.ndarray]:
        cur, cnt = state
        return (_shortcut_step_vec(c, cur), cnt + (cur & 1))

    orb, odd_cnt = functools.reduce(_step_cnt, range(n), (xs, np.zeros_like(xs)))
    k_req = math.ceil(n / LOG2_3)
    surv_orb = orb[odd_cnt >= k_req]
    mod = 3**k_mod
    res = surv_orb % mod
    counts = np.bincount(res, minlength=mod).astype(np.float64) / float(surv_orb.size)
    r_grid = np.arange(1, mod, dtype=np.float64)[:, None]
    u_grid = np.arange(mod, dtype=np.float64)[None, :]
    angles = (2.0 * math.pi / float(mod)) * (r_grid * u_grid)
    mags = np.abs((np.cos(angles) + 1j * np.sin(angles)) @ counts)
    return float(np.max(mags))


def _exact_extreme_tv_bound(n: int, s: int, m: int) -> float:
    block = 1 << (n + s)
    rem = m % block
    two_n = 1 << n
    two_s = 1 << s
    q = rem // two_n
    r = rem % two_n
    mu = float(rem) / float(two_s)
    return (float(q) * (float(two_n) - mu) + max(float(r) - mu, 0.0)) / float(m)


def _smooth_concave_tv_bound(n: int, s: int, m: int) -> float:
    block = 1 << (n + s)
    rem = m % block
    return float(rem * (block - rem)) / float(m * block)


def _empirical_interval_tv(c: int, n: int, s: int, x0: int, m: int) -> float:
    xs = np.arange(x0, x0 + m, dtype=np.int64)
    orb = _orbit_c_vec(c, n, xs)
    codes = _parity_code_vec(c, s, orb)
    return _tv_dist_uniform_codes(codes, 1 << s)


def _draw_panel_a(ax: plt.Axes) -> None:
    n_grid = np.logspace(np.log10(6.0), 6.0, 500)
    u_over_n = _u_collatz518(n_grid) / n_grid
    ln_over_n = np.log(n_grid) / n_grid
    two_over_sqrt = 2.0 / np.sqrt(n_grid)

    n_bin = np.array([6, 8, 10, 12, 16, 20, 30, 50, 80, 120, 200, 400, 800, 1600], dtype=np.int64)
    r_bin = np.array(tuple(map(lambda nv: _exact_binomial_cramer_rate(int(nv)), n_bin)))

    ax.axhline(
        C_STAR,
        color=OI_TEAL,
        lw=2.2,
        ls="-",
        label=r"Uniform Cramér rate $c_* = 0.050044$",
        zorder=4,
    )
    ax.plot(
        n_bin,
        r_bin,
        color=OI_ORANGE,
        lw=2.0,
        ls="-",
        marker="o",
        markersize=4.0,
        markerfacecolor="white",
        markeredgewidth=1.2,
        label=r"Exact finite-$n$ saving $-\frac{1}{n}\log_2(|S_n|/2^n)$ ($\forall x_0$, odd $c$)",
        zorder=5,
    )
    ax.plot(
        n_grid,
        u_over_n,
        color=OI_BLUE,
        lw=2.2,
        ls="-",
        label=r"Scale ratio $U(n)/n \to 0$ (zero bump over $c_*$)",
        zorder=5,
    )
    ax.plot(
        n_grid,
        ln_over_n,
        color=OI_SKY,
        lw=1.7,
        ls="--",
        label=r"Lean upper bound $(\ln n)/n$",
        zorder=3,
    )
    ax.plot(
        n_grid,
        two_over_sqrt,
        color=OI_SLATE,
        lw=1.5,
        ls=":",
        label=r"Lean squeeze envelope $2/\sqrt{n}$",
        zorder=2,
    )

    n_marks = np.array([6.0, 18.0, 100.0, 1000.0, 10000.0, 1000000.0])
    u_marks = _u_collatz518(n_marks) / n_marks
    ax.scatter(n_marks, u_marks, color=OI_BLUE, edgecolor="white", s=34, marker="D", zorder=6)

    ax.annotate(
        r"$n=100$: $U(n)/n = 5.08\times 10^{-3}$",
        xy=(100.0, float(_u_collatz518(np.array([100.0]))[0] / 100.0)),
        xytext=(38.0, 1.8e-4),
        fontsize=6.15,
        fontweight="bold",
        color=OI_BLUE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_BLUE, "lw": 0.9},
        bbox={"boxstyle": "round,pad=0.20", "facecolor": "white", "edgecolor": OI_BLUE, "alpha": 0.94},
    )
    ax.annotate(
        r"Exact convergence to $c_*$",
        xy=(1600.0, float(r_bin[-1])),
        xytext=(2.6e4, 0.28),
        fontsize=6.15,
        fontweight="bold",
        color=OI_ORANGE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_ORANGE, "lw": 0.9},
        bbox={"boxstyle": "round,pad=0.20", "facecolor": "white", "edgecolor": OI_ORANGE, "alpha": 0.94},
    )

    ax.text(
        0.03,
        0.035,
        "Uniform-in-translate envelope:\n"
        r"$\forall$ odd $c, 3 \nmid c,\; \forall x_0, J \geq 1:$" "\n"
        r"$G_{nJ}(S_{n,J}(x_0)) \leq 2^{\mathrm{shift}(1)}\,2^{(1 - c_*)n}$" "\n"
        "unconditional_c_prime_gt_cramer_achieved\n"
        "= false  (collatz_conjecture_closed = false)",
        transform=ax.transAxes,
        ha="left",
        va="bottom",
        fontsize=5.5,
        color=OI_BLACK,
        bbox={"boxstyle": "round,pad=0.25", "facecolor": "white", "edgecolor": OI_TEAL, "alpha": 0.95},
    )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(5.0, 1.6e6)
    ax.set_ylim(7.0e-7, 1.6)
    ax.set_xticks([1e1, 1e2, 1e3, 1e4, 1e5, 1e6])
    ax.set_yticks([1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 1e-1, 1e0])
    ax.set_xlabel(r"Chunk length $n$ ($\log_{10}$ scale)")
    ax.set_ylabel(r"Per-step exponent / ratio ($\log_{10}$ scale)")
    ax.set_title(r"Uniform Cramér Compression & $U(n)/n \to 0$")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.19),
        ncol=1,
        fontsize=6.15,
        frameon=True,
        framealpha=0.96,
    )
    _panel_tag(ax, "(A)")


def _draw_panel_b(ax: plt.Axes) -> None:
    ns = np.array([6, 7, 8, 9, 10, 11, 12, 13, 14], dtype=np.int64)

    # Exact Lean-proved fibre theorems evaluated directly across n = 6..14
    tv_sep_c1 = np.array(tuple(map(lambda nv: _fibre_separated_tv(1, int(nv), 27, 1), ns)))
    tv_ovl_c1 = np.array(tuple(map(lambda nv: _fibre_bit2_overlap_tv(1, int(nv), 27), ns)))

    # Illustrative exact ballot-conditioned finite-window curves on [1, 1 + 2^n)
    tv_bal_v1 = np.array(tuple(map(lambda nv: _ballot_b4_vs_tv(1, int(nv), 1), ns)))
    tv_bal_v3 = np.array(tuple(map(lambda nv: _ballot_b4_vs_tv(1, int(nv), 3), ns)))

    # Exact mod-3^2 maximal non-trivial Fourier magnitude across c in {1, 5, 7}
    bias_c1 = np.array(tuple(map(lambda nv: _mod3k_max_fourier_bias(1, int(nv), 2), ns)))
    bias_c5 = np.array(tuple(map(lambda nv: _mod3k_max_fourier_bias(5, int(nv), 2), ns)))
    bias_c7 = np.array(tuple(map(lambda nv: _mod3k_max_fourier_bias(7, int(nv), 2), ns)))
    max_spread = float(np.max(np.maximum(np.abs(bias_c1 - bias_c5), np.abs(bias_c1 - bias_c7))))

    ax.plot(
        ns,
        bias_c1,
        color=OI_PURPLE,
        lw=2.0,
        ls="-",
        marker="D",
        markersize=4.8,
        label=r"Mod-$3^2$ max bias ($c{=}1,5,7$ collapse; spread $< 10^{-15}$)",
        zorder=5,
    )
    ax.scatter(ns, bias_c5, facecolors="none", edgecolors=OI_BLACK, s=56, marker="o", lw=1.0, zorder=6)
    ax.scatter(ns, bias_c7, color=OI_GOLD, s=30, marker="x", lw=1.1, zorder=7)

    ax.plot(
        ns,
        tv_ovl_c1,
        color=OI_ORANGE,
        lw=2.2,
        ls="--",
        marker="s",
        markersize=4.4,
        label=r"Fibre bit-2 self-overlap (tautology): $\mathrm{TV} = 1/2$ ($\forall$ odd $c$)",
        zorder=5,
    )
    ax.plot(
        ns,
        tv_bal_v3,
        color=OI_GOLD,
        lw=1.6,
        ls=":",
        marker="^",
        markersize=4.3,
        label=r"Ballot $(b_4, V_3)$ vs. $P_{b_4}\!\otimes\!\mathrm{Unif}$ on $[1, 2^n{+}1)$ (locks at $1/2$)",
        zorder=4,
    )
    ax.plot(
        ns,
        tv_bal_v1,
        color=OI_SKY,
        lw=1.9,
        ls="-.",
        marker="o",
        markersize=4.2,
        label=r"Ballot $(b_4, V_1)$ vs. $P_{b_4}\!\otimes\!\mathrm{Unif}$ on $[1, 2^n{+}1)$ (decay)",
        zorder=4,
    )
    ax.plot(
        ns,
        tv_sep_c1,
        color=OI_TEAL,
        lw=2.2,
        ls="-",
        marker="o",
        markersize=4.6,
        label=r"Fibre separated $(T_c^{[n]}\,\mathrm{mod}\,2, b_4)$ & $(\mathrm{mod}\,4, b_4)$: $\mathrm{TV} = 0$",
        zorder=6,
    )

    ax.annotate(
        f"Cross-c mod-9 collapse (numerical)\n(c = 1, 5, 7 spread = {max_spread:.1e})",
        xy=(10.0, float(bias_c1[4])),
        xytext=(10.4, 0.815),
        fontsize=6.0,
        fontweight="bold",
        color=OI_PURPLE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_PURPLE, "lw": 0.85},
        bbox={"boxstyle": "round,pad=0.20", "facecolor": "white", "edgecolor": OI_PURPLE, "alpha": 0.94},
    )
    ax.text(
        14.1,
        0.462,
        r"Bit-2 self-overlap ($\mathrm{TV} = 1/2$)",
        fontsize=6.0,
        fontweight="bold",
        color=OI_ORANGE,
        ha="right",
        va="top",
    )
    ax.annotate(
        r"Exact Walsh $L^2 = 0,\; \mathrm{TV} = 0$ on size-$2^4$ fibres (mod $2^{n+4}$)",
        xy=(11.0, 0.0),
        xytext=(10.7, 0.21),
        fontsize=5.65,
        fontweight="bold",
        color=OI_TEAL,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_TEAL, "lw": 0.85},
        bbox={"boxstyle": "round,pad=0.20", "facecolor": "white", "edgecolor": OI_TEAL, "alpha": 0.95},
    )

    ax.set_xlim(5.6, 14.4)
    ax.set_ylim(-0.045, 0.91)
    ax.set_xticks([6, 8, 10, 12, 14])
    ax.set_yticks([0.0, 0.2, 0.4, 0.5, 0.6, 0.8])
    ax.set_xlabel(r"Step horizon $n$ (integer steps)")
    ax.set_ylabel(r"Total variation distance / Fourier magnitude")
    ax.set_title(r"Separated Carries, Bit-2 Self-Overlap, & Mod-$3^k$ Bias")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.19),
        ncol=1,
        fontsize=6.10,
        frameon=True,
        framealpha=0.96,
    )
    _panel_tag(ax, "(B)")


def _draw_panel_c(ax: plt.Axes) -> None:
    s_vals = np.array([1, 2, 3, 4], dtype=np.int64)
    gap = 1.0 - np.power(2.0, -C_STAR * s_vals.astype(np.float64))
    thr_341 = 1.0 / gap
    thr_342 = thr_341 / 4.0

    width = 0.34
    ax.bar(
        s_vals - width / 2.0,
        thr_341,
        width=width,
        color=OI_SKY,
        alpha=0.80,
        edgecolor=OI_BLACK,
        lw=0.85,
        hatch="//",
        label=r"Baseline sufficient $M/L = (1 - 2^{-c_* s})^{-1}$",
        zorder=3,
    )
    ax.bar(
        s_vals + width / 2.0,
        thr_342,
        width=width,
        color=OI_TEAL,
        alpha=0.88,
        edgecolor=OI_BLACK,
        lw=0.85,
        label=r"Smooth concave sufficient $M/L$ ($4\times$ lower)",
        zorder=3,
    )

    def _label_bar_pair(idx: int) -> None:
        sv = float(s_vals[idx])
        v1 = float(thr_341[idx])
        v2 = float(thr_342[idx])
        ax.text(
            sv - width / 2.0,
            v1 + 0.55,
            f"{v1:.2f}",
            ha="center",
            va="bottom",
            fontsize=6.35,
            fontweight="bold",
            color=OI_SLATE,
        )
        ax.text(
            sv + width / 2.0,
            v2 + 0.55,
            f"{v2:.2f}",
            ha="center",
            va="bottom",
            fontsize=6.35,
            fontweight="bold",
            color=OI_TEAL,
        )

    tuple(map(_label_bar_pair, range(len(s_vals))))

    # Certified non-aligned 4.0x separation witness: n = 2, s = 2, L = 16, m = 100 -> M/L = 6.25
    ax.scatter(
        [2.0],
        [100.0 / 16.0],
        marker="*",
        s=110,
        color=OI_ORANGE,
        edgecolor=OI_BLACK,
        lw=0.8,
        label=r"Kernel witness ($n{=}2, s{=}2, m{=}100$): $M/L = 6.25$",
        zorder=7,
    )
    ax.annotate(
        "m = 100 witness:\nSmooth < 1\nBaseline > 1",
        xy=(2.0, 6.25),
        xytext=(2.70, 15.2),
        fontsize=5.8,
        fontweight="bold",
        color=OI_ORANGE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_ORANGE, "lw": 0.9},
        bbox={"boxstyle": "round,pad=0.18", "facecolor": "white", "edgecolor": OI_ORANGE, "alpha": 0.95},
    )

    # Upper-right inset: exact ratio = 1 sharpness for n = 2, s = 2, L = 16, m = 16..32
    inset = ax.inset_axes([0.44, 0.54, 0.54, 0.43])
    ms = np.arange(16, 33, dtype=np.int64)
    sc_curve = np.array(tuple(map(lambda mv: _smooth_concave_tv_bound(2, 2, int(mv)), ms)))
    ex_curve = np.array(tuple(map(lambda mv: _exact_extreme_tv_bound(2, 2, int(mv)), ms)))
    emp_c1 = np.array(tuple(map(lambda mv: _empirical_interval_tv(1, 2, 2, 1, int(mv)), ms)))
    emp_c5 = np.array(tuple(map(lambda mv: _empirical_interval_tv(5, 2, 2, 1, int(mv)), ms)))
    emp_c7 = np.array(tuple(map(lambda mv: _empirical_interval_tv(7, 2, 2, 1, int(mv)), ms)))

    inset.plot(ms, sc_curve, color=OI_BLUE, lw=1.35, ls="--", label="Concave")
    inset.plot(ms, ex_curve, color=OI_TEAL, lw=1.55, ls="-", label="Extreme")
    inset.plot(ms, emp_c1, color=OI_SLATE, lw=0.95, ls=":", marker="o", markersize=2.4, label="c=1,5,7")
    inset.scatter(ms, emp_c5, color=OI_GOLD, s=13, marker="^", zorder=5)
    inset.scatter(ms, emp_c7, color=OI_PURPLE, s=13, marker="x", lw=0.85, zorder=5)

    # Exact ratio = 1 kernel witnesses at m = 17 (R = 1) and m = 31 (R = 15)
    w_ms = np.array([17, 31], dtype=np.int64)
    w_tv = np.array([0.75 / 17.0, 0.75 / 31.0])
    inset.scatter(w_ms, w_tv, color=OI_ORANGE, edgecolor=OI_BLACK, s=38, marker="D", zorder=7)
    inset.annotate(
        "m=17\nratio=1",
        xy=(17.0, 0.75 / 17.0),
        xytext=(17.3, 0.145),
        fontsize=5.35,
        fontweight="bold",
        color=OI_ORANGE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_ORANGE, "lw": 0.75},
    )
    inset.annotate(
        "m=31\nratio=1",
        xy=(31.0, 0.75 / 31.0),
        xytext=(30.4, 0.130),
        fontsize=5.35,
        fontweight="bold",
        color=OI_ORANGE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_ORANGE, "lw": 0.75},
    )
    inset.set_xlim(15.4, 32.6)
    inset.set_ylim(-0.01, 0.235)
    inset.set_xticks([16, 20, 24, 28, 32])
    inset.set_yticks([0.0, 0.08, 0.16])
    inset.tick_params(labelsize=5.7)
    inset.set_xlabel(r"Length $m$ ($n{=}2, s{=}2, L{=}16$)", fontsize=5.85, labelpad=1.2)
    inset.set_ylabel("TV", fontsize=5.85, labelpad=1.2)
    inset.set_title(r"Sharpness ($c \in \{1,5,7\}$, ratio $= 1$)", fontsize=6.05, fontweight="bold", pad=2.0)
    inset.grid(alpha=0.22, linestyle="--")
    inset.legend(loc="upper center", fontsize=4.9, frameon=True, framealpha=0.94, handlelength=1.2, ncol=3, columnspacing=0.6)

    ax.set_xlim(0.45, 4.55)
    ax.set_ylim(0.0, 41.0)
    ax.set_xticks([1, 2, 3, 4])
    ax.set_xticklabels(["s = 1\n[7.3, 7.4]", "s = 2\n[3.7, 3.8]", "s = 3\n[2.5, 2.6]", "s = 4\n[1.9, 2.0]"])
    ax.set_yticks([0, 5, 10, 15, 20, 25, 30, 35])
    ax.set_xlabel(r"Lookahead bits $s$ (with certified smooth $M/L$ bracket)")
    ax.set_ylabel(r"Threshold ratio $M / L$ ($L = 2^{n+s}$)")
    ax.set_title(r"Non-Aligned Remainder Sharpness & $4\times$ Threshold Reduction")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.22),
        ncol=1,
        fontsize=6.10,
        frameon=True,
        framealpha=0.96,
    )
    _panel_tag(ax, "(C)")


def _build_fig_pt_3(out_path: pathlib.Path = OUT_PATH) -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(17.6, 5.95))
    fig.subplots_adjust(left=0.055, right=0.985, wspace=0.33, bottom=0.27, top=0.83)

    _draw_panel_a(axes[0])
    _draw_panel_b(axes[1])
    _draw_panel_c(axes[2])

    fig.suptitle(
        r"Odd-$c$ Uniform Interval Compression, Separated Base-4 Carry Decoupling, "
        r"and Non-Aligned Remainder Sharpness ($4\times$ Threshold Reduction)",
        fontsize=11.3,
        fontweight="bold",
        y=0.965,
    )
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out_path


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Generate 300 DPI Paper 4 figure (ID-free publication labels by default)."
    )
    parser.add_argument(
        "--out",
        type=pathlib.Path,
        default=OUT_PATH,
        help="Destination PNG path",
    )
    parser.add_argument(
        "--public",
        action="store_true",
        help="Explicitly select public ID-free labels (already enabled by default).",
    )
    args = parser.parse_args()
    _configure_style()
    out = _build_fig_pt_3(args.out)
    print(f"Generated {out} ({out.stat().st_size:,} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | generate_posttao_interval_compression_figure.py | Approved | 2027-01-02
