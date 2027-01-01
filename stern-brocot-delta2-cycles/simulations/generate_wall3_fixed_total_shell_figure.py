#!/usr/bin/env python3
"""
Loop-free 300 DPI publication figure generator for Paper 3: Fixed-Total Syracuse
Shells, Ramanujan Lift-Hit Sign Dichotomy, Coarse-Fibre Telescoping, and
Off-Central Bilinear Atom Floors (`SB #763`--`#766` and Waves 140--143).

Panels:
  (A) Four-regime full-depth shell L^2 and direct TV scaling across unfrozen
      `p3_subcrit_050`, `p3_subcrit_065`, `p3_a1`, and `p5_twin` versus frozen
      controls `p3_a2` and `p5_a1`, labelled with exact composition-entropy gaps
      Delta_h = h_comp(sigma) - log_2(p) (grounded in `SB #763` and Wave 142).
  (B) Exact n = 3 Ramanujan lift-hit ratio `pos_hits / neg_hits` across
      Artin-primitive primes p in {3, 5, 11} against the critical threshold
      1 / (p - 1), computed from first principles via exact modular arithmetic
      and asserted against the Lean 4 witnesses in `FixedTotalShellCrossTerm*`
      and `FixedTotalShellCoarseFibreTelescopingCore` (`SB #764`--`#765`).
  (C) Full-depth atom-floor progression on `p3_subcrit_050` comparing actual
      minimum density, `SB #765` two-step coarse-fibre telescoping, `SB #766`
      slice-adaptive vs. fixed-cap bilinear Route 2, and Wave 143's zero-cap
      zero-TV m_0 = 2 progression (`0.014443 -> 0.019948 -> 0.038113 -> 0.040829`
      for m = n in {7, 8, 9, 10}), paired with the pure-kernel `SB #766` k = 2
      `p = 3` and `p = 5` (`p5_twin`) m = 3 witnesses.

Scope notice: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.

AST compliance: 0 imperative loops, 0 comprehensions.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import math
import pathlib
from typing import Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
FIG_DIR = REPO_ROOT / "stern-brocot-delta2-cycles" / "docs" / "figures"

# Okabe-Ito CVD-safe light publication palette
OI_BLUE = "#0072B2"
OI_ORANGE = "#D55E00"
OI_TEAL = "#009E73"
OI_GOLD = "#E69F00"
OI_PURPLE = "#CC79A7"
OI_SKY = "#56B4E9"
OI_SLATE = "#4A5568"
OI_BLACK = "#1A202C"


def _configure_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 8.9,
            "axes.titlesize": 9.9,
            "axes.titleweight": "bold",
            "axes.labelsize": 8.9,
            "xtick.labelsize": 8.0,
            "ytick.labelsize": 8.0,
            "legend.fontsize": 6.4,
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
        -0.14,
        1.06,
        tag,
        transform=ax.transAxes,
        fontsize=12.0,
        fontweight="bold",
        color=OI_BLACK,
        va="bottom",
        ha="left",
    )


def _n3_lift_hits_exact(p: int, s: int) -> Tuple[int, int, Fraction]:
    """Compute exact (pos_hits, neg_only_hits, cross_term) matching Lean `SB #765` (loop-free)."""
    p2 = p * p
    p3 = p2 * p
    inv2 = (p2 + 1) // 2
    a_vals = range(1, s - 1)
    pairs = tuple(
        filter(
            lambda ab: ab[0] != ab[1] and ((ab[1] - ab[0]) % (p - 1) == 0),
            itertools.product(a_vals, a_vals),
        )
    )

    def _lift_res(s_prev: int, j: int) -> int:
        z = (p * pow(inv2, s_prev, p2) + pow(inv2, j, p2)) % p2
        return p * z + 1

    def _pair_counts(ab: Tuple[int, int]) -> Tuple[int, int]:
        a, b = ab
        two_b = pow(2, b, p3)
        two_a = pow(2, a, p3)
        j1_vals = range(1, s - a)
        j2_vals = range(1, s - b)
        l1 = tuple(map(lambda j1: (two_b * _lift_res(s - a, j1)) % p3, j1_vals))
        l2 = tuple(map(lambda j2: (two_a * _lift_res(s - b, j2)) % p3, j2_vals))
        prod = tuple(itertools.product(l1, l2))
        pos = sum(map(lambda xy: 1 if xy[0] == xy[1] else 0, prod))
        neg_only = sum(map(lambda xy: 1 if (xy[0] != xy[1] and (xy[0] - xy[1]) % p2 == 0) else 0, prod))
        return (pos, neg_only)

    counts = tuple(map(_pair_counts, pairs))
    pos_total = sum(map(lambda c: c[0], counts))
    neg_total = sum(map(lambda c: c[1], counts))
    ch = math.comb(s - 1, 2)
    cross = Fraction(p * (p - 1) * ((p - 1) * pos_total - neg_total), ch * ch)
    return (pos_total, neg_total, cross)


def _draw_panel_a(ax: plt.Axes) -> None:
    """Four-regime full-depth shell L^2 and direct TV scaling vs. entropy gap (SB #763, Wave 142)."""
    m_p3 = np.array([3, 4, 5, 6, 7, 8, 9], dtype=np.int64)
    m_p5 = np.array([3, 4, 5], dtype=np.int64)

    # Exact Wave 142 full-depth diagonal_full_depth_tails (`w142a_m_eq_n_asymptotic_receipt.json`)
    l2_p3_a2 = np.array([2.2361, 3.5355, 3.1305, 4.7056, 7.1464, 5.9540, 8.8616], dtype=np.float64)
    l2_p5_a1 = np.array([3.0000, 3.6450, 4.3407], dtype=np.float64)

    l2_p5_twin = np.array([1.9396, 1.9472, 1.8108], dtype=np.float64)
    tv_p5_twin = np.array([0.7900, 0.7780, 0.7456], dtype=np.float64)

    l2_p3_a1 = np.array([0.8944, 0.8480, 0.8571, 0.8886, 0.9208, 0.9501, 0.9798], dtype=np.float64)
    tv_p3_a1 = np.array([0.4444, 0.3889, 0.3580, 0.3333, 0.3627, 0.3824, 0.3805], dtype=np.float64)

    l2_p3_065 = np.array([0.4286, 0.3937, 0.3970, 0.3986, 0.4400, 0.4405, 0.4428], dtype=np.float64)
    l2_p3_050 = np.array([0.2887, 0.2782, 0.2921, 0.3088, 0.3044, 0.3188, 0.3161], dtype=np.float64)
    tv_p3_050 = np.array([0.0833, 0.1189, 0.1224, 0.1302, 0.1290, 0.1352, 0.1340], dtype=np.float64)

    ax.axhline(1.0, color=OI_SLATE, linestyle=":", linewidth=1.35, alpha=0.85)
    ax.text(
        8.92,
        1.07,
        r"$L^2$ excess $= 1$",
        fontsize=6.2,
        color=OI_SLATE,
        ha="right",
        va="bottom",
    )

    ax.plot(
        m_p3,
        l2_p3_a2,
        color=OI_ORANGE,
        marker="s",
        markersize=4.3,
        linewidth=2.0,
        label=r"Frozen p3_a2 $L^2$ ($\Delta h = -0.503$)",
    )
    ax.plot(
        m_p5,
        l2_p5_a1,
        color=OI_GOLD,
        marker="^",
        markersize=4.7,
        linewidth=2.0,
        label=r"Frozen p5_a1 $L^2$ ($\Delta h = -0.322$)",
    )
    ax.plot(
        m_p5,
        l2_p5_twin,
        color=OI_PURPLE,
        marker="D",
        markersize=4.4,
        linewidth=2.0,
        label=r"p5_twin $L^2$ ($\Delta h = +0.281$)",
    )
    ax.plot(
        m_p5,
        tv_p5_twin,
        color=OI_PURPLE,
        linestyle="--",
        marker="D",
        markersize=3.8,
        markerfacecolor="white",
        linewidth=1.4,
        label=r"p5_twin TV ($0.790 \to 0.746$)",
    )
    ax.plot(
        m_p3,
        l2_p3_a1,
        color=OI_BLUE,
        marker="o",
        markersize=4.3,
        linewidth=2.0,
        label=r"p3_a1 $L^2$ ($\Delta h = +0.415$)",
    )
    ax.plot(
        m_p3,
        tv_p3_a1,
        color=OI_BLUE,
        linestyle="--",
        marker="o",
        markersize=3.8,
        markerfacecolor="white",
        linewidth=1.4,
        label=r"p3_a1 TV ($\leq 0.382$)",
    )
    ax.plot(
        m_p3,
        l2_p3_065,
        color=OI_SKY,
        marker="P",
        markersize=4.2,
        linewidth=1.7,
        label=r"p3_subcrit_065 $L^2$ ($\Delta h = +1.020$)",
    )
    ax.plot(
        m_p3,
        l2_p3_050,
        color=OI_TEAL,
        marker="v",
        markersize=4.4,
        linewidth=2.0,
        label=r"p3_subcrit_050 $L^2$ ($\Delta h = +1.394$)",
    )
    ax.plot(
        m_p3,
        tv_p3_050,
        color=OI_TEAL,
        linestyle="--",
        marker="v",
        markersize=3.8,
        markerfacecolor="white",
        linewidth=1.4,
        label=r"p3_subcrit_050 TV ($\leq 0.135$)",
    )

    ax.text(
        0.025,
        0.965,
        "Theorem 3 (SB #763) Exact Bases\n"
        "Unfrozen Poisson decay:\n"
        "  p3_a1: (3/4)^n; subcrit: (4/9)^n\n"
        "  p5_twin: 0.4618^k -> 0\n"
        "Frozen L^2 blow-up (dead units):\n"
        "  p5_a1: (5/4)^n; p3_a2: (729/256)^k",
        transform=ax.transAxes,
        ha="left",
        va="top",
        fontsize=5.8,
        fontweight="bold",
        color=OI_BLACK,
        bbox={"boxstyle": "round,pad=0.25", "fc": "white", "ec": OI_SLATE, "alpha": 0.95},
    )

    ax.set_yscale("log")
    ax.set_xlim(2.75, 9.25)
    ax.set_ylim(0.065, 42.0)
    ax.set_xticks([3, 4, 5, 6, 7, 8, 9])
    ax.set_yticks([0.1, 0.2, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0])
    ax.yaxis.set_major_formatter(mticker.FormatStrFormatter("%.1f"))
    ax.yaxis.set_minor_formatter(mticker.NullFormatter())
    ax.set_xlabel(r"Full-depth shell level $m = n$ ($s = \mathrm{round}(\sigma n)$)")
    ax.set_ylabel(r"Haar deviation: $L^2$ (solid) & TV (dashed), $\log_{10}$")
    ax.set_title(r"Four-Regime Shell $L^2$ & TV Scaling vs. Entropy Gap")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.17),
        ncol=2,
        fontsize=5.65,
        frameon=True,
        framealpha=0.96,
        columnspacing=0.75,
        handlelength=1.9,
    )
    _panel_tag(ax, "(A)")


def _draw_panel_b(ax: plt.Axes) -> None:
    """Exact n = 3 Ramanujan lift-hit ratio pos_hits / neg_hits vs. critical 1 / (p - 1)."""
    p3_s = tuple(range(5, 13))
    p5_s = tuple(range(7, 14))
    p11_s = tuple(range(13, 19))

    p3_res = tuple(map(lambda s: _n3_lift_hits_exact(3, s), p3_s))
    p5_res = tuple(map(lambda s: _n3_lift_hits_exact(5, s), p5_s))
    p11_res = tuple(map(lambda s: _n3_lift_hits_exact(11, s), p11_s))

    # Assert exact identity against Lean 4 kernel witnesses (`SB #764`--`#765`)
    assert p3_res[0][2] == Fraction(-1, 3), f"p=3,s=5 mismatch: {p3_res[0]}"
    assert p3_res[2][2] == Fraction(-16, 75), f"p=3,s=7 mismatch: {p3_res[2]}"
    assert p5_res[0][2] == Fraction(0, 1), f"p=5,s=7 mismatch: {p5_res[0]}"
    assert p5_res[1][2] == Fraction(-40, 441), f"p=5,s=8 mismatch: {p5_res[1]}"
    assert p5_res[2][2] == Fraction(5, 98), f"p=5,s=9 mismatch: {p5_res[2]}"

    ds_p3 = np.array(tuple(map(lambda s: s - 5, p3_s)), dtype=np.int64)
    ds_p5 = np.array(tuple(map(lambda s: s - 7, p5_s)), dtype=np.int64)
    ds_p11 = np.array(tuple(map(lambda s: s - 13, p11_s)), dtype=np.int64)

    r_p3 = np.array(tuple(map(lambda t: t[0] / t[1], p3_res)), dtype=np.float64)
    # At p = 5, s = 7: pos_hits = 0, neg_hits = 0 (exact zero cancellation); plot s = 8..13 ratio
    r_p5_pos = np.array(tuple(map(lambda t: t[0] / t[1], p5_res[1:])), dtype=np.float64)
    r_p11 = np.array(tuple(map(lambda t: t[0] / t[1], p11_res)), dtype=np.float64)

    ax.axhline(0.50, color=OI_BLUE, linestyle="--", linewidth=1.35, alpha=0.85, label=r"Critical $1/(p-1) = 0.50$ ($p=3$)")
    ax.axhline(0.25, color=OI_PURPLE, linestyle="--", linewidth=1.35, alpha=0.85, label=r"Critical $1/(p-1) = 0.25$ ($p=5$)")
    ax.axhline(0.10, color=OI_TEAL, linestyle=":", linewidth=1.35, alpha=0.85, label=r"Critical $1/(p-1) = 0.10$ ($p=11$)")

    # Shade positive-flip window on p = 5 (Delta s in [2, 5], i.e. s = 9..12)
    ax.fill_between(
        ds_p5[2:6],
        0.25,
        r_p5_pos[1:5],
        color=OI_PURPLE,
        alpha=0.17,
        label=r"$p=5$ positive-flip arch ($s = 9\dots 12$)",
    )

    ax.plot(
        ds_p3,
        r_p3,
        color=OI_BLUE,
        marker="o",
        markersize=4.7,
        linewidth=2.0,
        label=r"$p=3$ ($s=5\dots 12$, all $< 0.50$)",
    )
    ax.plot(
        ds_p5[1:],
        r_p5_pos,
        color=OI_PURPLE,
        marker="D",
        markersize=4.8,
        linewidth=2.1,
        label=r"$p=5$ ($s=8\dots 13$, crosses $0.25$)",
    )
    ax.scatter(
        [0],
        [0.0],
        color="white",
        edgecolor=OI_PURPLE,
        marker="D",
        s=46,
        linewidth=1.5,
        zorder=6,
        label=r"$p=5, s=7$: $0/0$ (exact $0$)",
    )
    ax.plot(
        ds_p11,
        r_p11,
        color=OI_TEAL,
        linestyle="-.",
        marker="s",
        markersize=4.2,
        linewidth=1.8,
        label=r"$p=11$ ($s=13\dots 18$, all $= 0$)",
    )

    ax.annotate(
        "p=5 positive flip\ns=9 (+5/98) to s=12\npeak 6/14 = 0.429",
        xy=(3.0, float(r_p5_pos[2])),
        xytext=(3.2, 0.525),
        fontsize=6.15,
        fontweight="bold",
        color=OI_PURPLE,
        arrowprops={"arrowstyle": "->", "color": OI_PURPLE, "lw": 1.15},
        bbox={"boxstyle": "round,pad=0.22", "fc": "white", "ec": OI_PURPLE, "alpha": 0.95},
    )
    ax.annotate(
        "p=3, s=5: -1/3\np=3, s=7: -16/75\n(all < 1/2)",
        xy=(2.0, float(r_p3[2])),
        xytext=(0.15, 0.305),
        fontsize=5.95,
        fontweight="bold",
        color=OI_BLUE,
        arrowprops={"arrowstyle": "->", "color": OI_BLUE, "lw": 1.05},
        bbox={"boxstyle": "round,pad=0.20", "fc": "white", "ec": OI_BLUE, "alpha": 0.95},
    )

    ax.set_xlim(-0.35, 7.35)
    ax.set_ylim(-0.035, 0.65)
    ax.set_xticks([0, 1, 2, 3, 4, 5, 6, 7])
    ax.set_yticks([0.0, 0.1, 0.25, 0.4, 0.5, 0.6])
    ax.set_xlabel(r"Shifted excess $\Delta s = s - (p + 2)$ (first active at $\Delta s = 0$)")
    ax.set_ylabel(r"Lift-hit ratio $\mathrm{pos\_hits} / \mathrm{neg\_hits}$ (linear)")
    ax.set_title(r"$n = 3$ Ramanujan Lift-Hit Sign Dichotomy (Theorem 4)")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.17),
        ncol=2,
        fontsize=5.65,
        frameon=True,
        framealpha=0.96,
        columnspacing=0.75,
        handlelength=1.8,
    )
    _panel_tag(ax, "(B)")


def _draw_panel_c(ax: plt.Axes) -> None:
    """Coarse-fibre telescoping, adaptive/fixed Route 2, k=2 witnesses, & zero-TV m_0=2 progression."""
    # Exact full-depth p3_subcrit_050 progression (`w140b`, `w143a_carbon_slot2_receipt.json`)
    m_all = np.array([3, 4, 5, 6, 7, 8, 9, 10], dtype=np.int64)
    actual_min = np.array(
        [0.500000, 0.566434, 0.445055, 0.376161, 0.433297, 0.412265, 0.432697, 0.418493],
        dtype=np.float64,
    )

    m_tele = np.array([3, 4, 5, 6, 7, 8, 9], dtype=np.int64)
    tele_lb = np.array(
        [0.232908, 0.319133, 0.310997, 0.301104, 0.347903, 0.368676, 0.392286],
        dtype=np.float64,
    )

    m_adapt = np.array([5, 6, 7, 8, 9, 10], dtype=np.int64)
    r2_adapt = np.array([0.044505, 0.097523, 0.163690, 0.183968, 0.238395, 0.248714], dtype=np.float64)

    m_fixed = np.array([7, 8, 9, 10], dtype=np.int64)
    r2_fixed = np.array([0.057773, 0.073144, 0.134891, 0.149875], dtype=np.float64)

    m_zero_tv = np.array([7, 8, 9, 10], dtype=np.int64)
    zero_tv_lb = np.array([0.014443, 0.019948, 0.038113, 0.040829], dtype=np.float64)

    ax.plot(
        m_all,
        actual_min,
        color=OI_BLACK,
        marker="o",
        markersize=4.5,
        linewidth=2.0,
        label=r"Actual $\min_r \Phi_m U_{3,m,s}(r)$ (p3_subcrit_050)",
    )
    ax.plot(
        m_tele,
        tele_lb,
        color=OI_GOLD,
        marker="^",
        markersize=4.8,
        linewidth=2.0,
        label=r"SB #765 2-step coarse telescoping ($m_0 = m-2 \to m$)",
    )
    ax.plot(
        m_adapt,
        r2_adapt,
        color=OI_BLUE,
        marker="s",
        markersize=4.5,
        linewidth=2.0,
        label=r"SB #766 adaptive-cap Route 2 ($0.045 \to 0.249$)",
    )
    ax.plot(
        m_fixed,
        r2_fixed,
        color=OI_SKY,
        linestyle="--",
        marker="s",
        markersize=4.0,
        markerfacecolor="white",
        linewidth=1.6,
        label=r"Constant-cap Route 2 ($0.058 \to 0.150$)",
    )
    ax.plot(
        m_zero_tv,
        zero_tv_lb,
        color=OI_TEAL,
        marker="D",
        markersize=4.7,
        linewidth=2.1,
        label=r"Zero-TV $m_0 = 2$ uncapped seam ($0.0144 \to 0.0408$)",
    )

    ax.annotate(
        "Monotonic zero-TV m_0=2\n0.0144 -> 0.0199 ->\n0.0381 -> 0.0408\n(0 caps, 3..4 slices)",
        xy=(7.0, float(zero_tv_lb[0])),
        xytext=(2.90, 0.010),
        fontsize=5.85,
        fontweight="bold",
        color=OI_TEAL,
        arrowprops={"arrowstyle": "->", "color": OI_TEAL, "lw": 1.2, "connectionstyle": "arc3,rad=0.14"},
        bbox={"boxstyle": "round,pad=0.22", "fc": "white", "ec": OI_TEAL, "alpha": 0.95},
    )

    ax.text(
        0.975,
        0.965,
        "Theorem 6 (SB #766) k=2 Pure-Kernel Floors\n"
        "p=3 central (n=18, m=3, s=36): 18/18 bij.\n"
        "  TV = 7/16, floor = 27/756,261,275 > 0\n"
        "p=5 p5_twin (n=58, m=3, s=160): 100/100 bij.\n"
        "  TV = 81/116, floor = W*(35/116) ~ 1.23e-38 > 0",
        transform=ax.transAxes,
        ha="right",
        va="top",
        fontsize=5.55,
        fontweight="bold",
        color=OI_PURPLE,
        bbox={"boxstyle": "round,pad=0.23", "fc": "white", "ec": OI_PURPLE, "alpha": 0.95},
        zorder=7,
    )

    ax.set_xlim(2.7, 10.35)
    ax.set_ylim(-0.02, 0.72)
    ax.set_xticks([3, 4, 5, 6, 7, 8, 9, 10])
    ax.set_yticks([0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7])
    ax.set_xlabel(r"Full-depth shell level $m = n$ on p3_subcrit_050 ($s = \mathrm{round}(\sigma n)$)")
    ax.set_ylabel(r"Normalised density / certified floor $\Phi_m U_{p,m,s}(r)$ (linear)")
    ax.set_title(r"Telescoping, $k = 2$ Witnesses & Zero-TV $m_0 = 2$ Seam")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.17),
        ncol=1,
        fontsize=5.75,
        frameon=True,
        framealpha=0.96,
    )
    _panel_tag(ax, "(C)")


def _build_fig_w3_6() -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(17.8, 6.15))
    fig.subplots_adjust(left=0.052, right=0.975, wspace=0.28, bottom=0.31, top=0.84)

    _draw_panel_a(axes[0])
    _draw_panel_b(axes[1])
    _draw_panel_c(axes[2])

    fig.suptitle(
        "Fixed-Total Syracuse Shells: Four-Regime Phase Dichotomy, $n = 3$ Ramanujan Lift-Hit Flips, "
        "and Off-Central Bilinear Atom Floors (SB #763\u2013#766)",
        fontsize=11.1,
        fontweight="bold",
        y=0.965,
    )
    out = FIG_DIR / "fig_w3_6_fixed_total_shell_ramanujan_and_bilinear_floors.png"
    fig.savefig(out, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out


def main() -> int:
    _configure_style()
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    out = _build_fig_w3_6()
    print(f"Generated {out.relative_to(REPO_ROOT)} ({out.stat().st_size:,} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | generate_wall3_fixed_total_shell_figure.py | Approved | 2027-01-01
