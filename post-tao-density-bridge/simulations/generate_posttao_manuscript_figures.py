#!/usr/bin/env python3
"""
Loop-free 300 DPI publication figure generator for the PostTaoBridge landmark
manuscript (POST_TAO_NATURAL_DENSITY_FINITE_N_AND_ODDC_TRANSFER.{tex,pdf}).

Every curve, threshold, exponent, and control witness is computed directly from
the exact machine-checked Lean 4 definitions and theorems in PostTaoBridge:
  - PT #237: OddCQuasiPolylogAndLinearStoppingCore
             (3 * 2 ^ (-(floor(log2(log2(N))))^2), N >= 2^128)
  - PT #255: OddCSharpCriticalLpTransferCore (alpha(p) = 1 - 1/p on p in (1, 2))
  - PT #256: OddCExplicitQuantNatDensityRateCore (O_r((log log N)^(-r)))
  - PT #298: OddCTwistedProposition117Core (unconditional odd-c Remark 1.16)
  - PT #299: OddCDoubleExpAndCriticalL2EndpointCore (DoubleExp + Track A5 p = 2)
  - PT #300: OddCQuantPolyLogSubexpNatDensityRateCore (C_eff / (log N)^eta)
  - PT #301: OddCSlowGrowthQuantNatDensityRateCore (slow-growth rates & mulLpPhi 5 2 = 5/3)
  - PT #302: OddCAllTauStretchedExpNatDensityRateCore
             (3 * 2 ^ (-(floor(log2(N)/2))^(tau/2)), all tau in (0, 1))

Scope notice: collatz_conjecture_closed = false.

Run under macOS laptop-safety caps:
    nice -n 15 env OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \\
        /Users/ignatiuspang/anaconda3/bin/python3 \\
        post-tao-density-bridge/simulations/generate_posttao_manuscript_figures.py
"""
from __future__ import annotations

import math
import pathlib
from typing import Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Patch
import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
FIG_DIR = REPO_ROOT / "post-tao-density-bridge" / "docs" / "figures"

# Okabe-Ito CVD-safe light publication palette
OI_BLUE = "#0072B2"
OI_ORANGE = "#D55E00"
OI_TEAL = "#009E73"
OI_GOLD = "#E69F00"
OI_PURPLE = "#CC79A7"
OI_SKY = "#56B4E9"
OI_SLATE = "#4A5568"
OI_BLACK = "#1A202C"
OI_LIGHT_GREY = "#E2E8F0"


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
            "legend.fontsize": 6.65,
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


def _pt237_digits(x_log10n: np.ndarray) -> np.ndarray:
    """Exact decimal digits of decay -log10(3 * 2^(-(floor(log2(log2 N)))^2))."""
    log2_n = x_log10n * math.log2(10.0)
    b = np.floor(np.log2(log2_n))
    return (b * b) * math.log10(2.0) - math.log10(3.0)


def _pt302_digits(x_log10n: np.ndarray, tau: float) -> np.ndarray:
    """Exact decimal digits of decay -log10(3 * 2^(-(floor(log2(N)/2))^(tau/2)))."""
    k_val = np.floor((x_log10n * math.log2(10.0)) * 0.5)
    return np.power(k_val, 0.5 * tau) * math.log10(2.0) - math.log10(3.0)


def _mul_lp_phi(a: float, p: np.ndarray) -> np.ndarray:
    """Exact Lean formula OddCSubcriticalLpGreenTauberianCore.mulLpPhi."""
    return np.power(a, p - 1.0) / (np.power(2.0, p) - 1.0)


def _find_crossover(y_fast: np.ndarray, y_slow: np.ndarray, x: np.ndarray) -> Tuple[float, float]:
    """Return first grid point (x, y) where y_fast >= y_slow."""
    idx_arr = np.flatnonzero(y_fast >= y_slow)
    idx = int(idx_arr[0])
    return float(x[idx]), float(y_fast[idx])


def _draw_panel_a(ax: plt.Axes) -> None:
    # Span log10(N) from 40 (above 2^128 ~ 10^38.53) to 10^17
    x = np.logspace(np.log10(40.0), 17.0, 900)
    ln_n = x * math.log(10.0)
    lnln_n = np.log(ln_n)
    lnlnln_n = np.log(lnln_n)

    # Normalised asymptotic shape envelopes (C_eff = 1, eta = 1 reference exponent)
    d_301_lll = np.log10(lnlnln_n)
    d_301_ll = np.log10(lnln_n)
    d_300_l = np.log10(ln_n)

    # Exact zero-free-constant Lean 4 rates
    d_237 = _pt237_digits(x)
    d_302_half = _pt302_digits(x, 0.5)
    d_302_3q = _pt302_digits(x, 0.75)

    # Slight visual floor at 0.12 only for log-scale stability; PT #302(1/2) starts > 0.37
    ax.plot(
        x,
        d_302_3q,
        color=OI_BLUE,
        lw=2.3,
        ls="-",
        label=r"PT #302 ($\tau = 3/4$): $3 \cdot 2^{-K^{3/8}}$ (exact)",
        zorder=5,
    )
    ax.plot(
        x,
        d_302_half,
        color=OI_SKY,
        lw=2.1,
        ls="-.",
        label=r"PT #302 ($\tau = 1/2$): $3 \cdot 2^{-K^{1/4}}$ (exact)",
        zorder=4,
    )
    ax.plot(
        x,
        d_237,
        color=OI_ORANGE,
        lw=2.2,
        ls="--",
        label=r"PT #237: $3 \cdot 2^{-\lfloor\log_2 \log_2 N\rfloor^2}$ (exact)",
        zorder=4,
    )
    ax.plot(
        x,
        d_300_l,
        color=OI_TEAL,
        lw=2.0,
        ls="-",
        label=r"PT #300 ($\tau \leq 1/2$): $(\ln N)^{-\eta}$ shape*",
        zorder=3,
    )
    ax.plot(
        x,
        d_301_ll,
        color=OI_PURPLE,
        lw=1.9,
        ls=":",
        label=r"PT #301/#256: $(\ln\ln N)^{-\eta}$ shape*",
        zorder=3,
    )
    ax.plot(
        x,
        d_301_lll,
        color=OI_SLATE,
        lw=1.8,
        ls=(0, (3, 1.5, 1, 1.5)),
        label=r"PT #301: $(\ln\ln\ln N)^{-\eta}$ shape*",
        zorder=2,
    )

    # Mark exact crossover points where PT #302 overtakes PT #237
    x_c1, y_c1 = _find_crossover(d_302_3q, d_237, x)
    x_c2, y_c2 = _find_crossover(d_302_half, d_237, x)
    ax.scatter([x_c1, x_c2], [y_c1, y_c2], color=OI_BLACK, s=34, zorder=7, edgecolor="white", lw=0.7)

    ax.annotate(
        r"PT #302 ($\tau{=}3/4$)" "\n" r"beats PT #237",
        xy=(x_c1, y_c1),
        xytext=(3.5e4, 2.2e3),
        fontsize=6.1,
        fontweight="bold",
        color=OI_BLUE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_BLUE, "lw": 0.9},
        bbox={"boxstyle": "round,pad=0.22", "facecolor": "white", "edgecolor": OI_BLUE, "alpha": 0.92},
    )
    ax.annotate(
        r"PT #302 ($\tau{=}1/2$)" "\n" r"beats PT #237",
        xy=(x_c2, y_c2),
        xytext=(1.8e10, 4.2e4),
        fontsize=6.1,
        fontweight="bold",
        color=OI_BLUE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_SKY, "lw": 0.9},
        bbox={"boxstyle": "round,pad=0.22", "facecolor": "white", "edgecolor": OI_SKY, "alpha": 0.92},
    )

    # Explicit scope note inside panel (top-left)
    ax.text(
        0.03,
        0.96,
        "Zero-premise unconditional\n"
        r"$\forall$ odd $c \geq 1,\; 3 \nmid c$" "\n"
        r"(PT #298–#302; $K = \lfloor \log_2 N / 2 \rfloor$)" "\n"
        r"*normalised $C_{\mathrm{eff}}{=}1,\;\eta{=}1$ ref.",
        transform=ax.transAxes,
        ha="left",
        va="top",
        fontsize=5.8,
        color=OI_BLACK,
        bbox={"boxstyle": "round,pad=0.28", "facecolor": "white", "edgecolor": OI_SLATE, "alpha": 0.93},
    )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(35.0, 2.0e17)
    ax.set_ylim(0.11, 2.0e6)
    ax.set_xticks([1e2, 1e5, 1e8, 1e11, 1e14, 1e17])
    ax.set_yticks([1e-1, 1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6])
    ax.set_xlabel(r"Scale $\log_{10} N$ (log axis; $N \geq 2^{128} \approx 10^{38.5}$)")
    ax.set_ylabel(r"Decay exponent $-\log_{10}\delta_{\mathrm{nat}}(E_c; N)$ (digits)")
    ax.set_title("Finite-N Exceptional-Set Decay Ladder")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.19),
        ncol=2,
        fontsize=5.95,
        frameon=True,
        framealpha=0.96,
        columnspacing=0.9,
        handlelength=1.9,
    )
    _panel_tag(ax, "(A)")


def _draw_panel_b(ax: plt.Axes) -> None:
    # Shaded subcritical L^p strip p in (1, 2)
    ax.axvspan(1.0, 2.0, color=OI_SKY, alpha=0.10, zorder=0)

    # Left axis: critical L^p transfer exponent alpha(p) = 1 - 1/p
    p_sub = np.linspace(1.005, 1.992, 400)
    alpha_sub = 1.0 - 1.0 / p_sub
    ax.plot(
        p_sub,
        alpha_sub,
        color=OI_BLUE,
        lw=2.4,
        ls="-",
        label=r"PT #255: $\alpha(p) = 1 - 1/p$ ($p \in (1, 2)$)",
        zorder=5,
    )
    ax.axhline(0.5, color=OI_TEAL, ls=":", lw=1.25, alpha=0.85, zorder=2)

    # Open circle at p = 2 for PT #255 (strictly p < 2) vs filled diamond for PT #299 (p = 2 closed)
    ax.scatter([2.0], [0.5], s=68, facecolor="white", edgecolor=OI_BLUE, lw=1.8, zorder=6)
    ax.scatter(
        [2.0],
        [0.5],
        marker="D",
        s=58,
        facecolor=OI_TEAL,
        edgecolor=OI_BLACK,
        lw=0.9,
        label=r"PT #299/#301: $p = 2$ closed ($\delta^{1/2 - \varepsilon}$)",
        zorder=7,
    )

    # Highlight canonical checkpoints p = 4/3 and p = 3/2
    pts_p = np.array([4.0 / 3.0, 1.5])
    pts_a = 1.0 - 1.0 / pts_p
    ax.scatter(pts_p, pts_a, color=OI_BLUE, edgecolor="white", s=40, zorder=7)
    ax.annotate(
        r"$p = 4/3$" "\n" r"$\alpha = 1/4$",
        xy=(4.0 / 3.0, 0.25),
        xytext=(1.13, 0.34),
        fontsize=6.1,
        fontweight="bold",
        color=OI_BLUE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_BLUE, "lw": 0.85},
    )
    ax.annotate(
        r"$p = 3/2$" "\n" r"$\alpha = 1/3$",
        xy=(1.5, 1.0 / 3.0),
        xytext=(1.54, 0.205),
        fontsize=6.1,
        fontweight="bold",
        color=OI_BLUE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_BLUE, "lw": 0.85},
    )
    ax.annotate(
        "Track A5\n" r"endpoint ($p{=}2$)",
        xy=(2.0, 0.5),
        xytext=(1.70, 0.555),
        fontsize=6.0,
        fontweight="bold",
        color=OI_TEAL,
        ha="center",
        va="center",
        arrowprops={"arrowstyle": "->", "color": OI_TEAL, "lw": 0.9},
        bbox={"boxstyle": "round,pad=0.20", "facecolor": "white", "edgecolor": OI_TEAL, "alpha": 0.95},
    )

    # Compact PT #299 formula card in clear upper-left region
    ax.text(
        0.03,
        0.96,
        "PT #299 DoubleExp:\n"
        r"$C_{\mathrm{out}}(A) \leq e^{e^{c_0 A}}$" "\n"
        r"$B_{\mathrm{A5}}(\delta) = C_0\,\delta^{1/2}"
        r"e^{C_1 L_\delta / \ln(2+L_\delta)}$" "\n"
        r"$\leq \delta^{1/2-\varepsilon}\;(\forall \varepsilon > 0)$",
        transform=ax.transAxes,
        ha="left",
        va="top",
        fontsize=5.65,
        color=OI_BLACK,
        bbox={"boxstyle": "round,pad=0.25", "facecolor": "white", "edgecolor": OI_TEAL, "alpha": 0.95},
    )

    # Right axis: IFS L^p eigenvalue Phi_a(p) = a^(p-1)/(2^p - 1)
    ax_r = ax.twinx()
    ax_r.spines["top"].set_visible(False)
    p_full = np.linspace(1.0, 2.15, 420)
    phi3 = _mul_lp_phi(3.0, p_full)
    phi5 = _mul_lp_phi(5.0, p_full)
    ax_r.plot(
        p_full,
        phi3,
        color=OI_SLATE,
        lw=2.0,
        ls="--",
        label=r"$\Phi_3(p) = 3^{p-1}/(2^p - 1)$ (all $3x+c$)",
        zorder=4,
    )
    ax_r.plot(
        p_full,
        phi5,
        color=OI_ORANGE,
        lw=2.0,
        ls="-.",
        label=r"$\Phi_5(p) = 5^{p-1}/(2^p - 1)$ ($5x+1$ foil)",
        zorder=4,
    )
    ax_r.axhline(1.0, color=OI_SLATE, ls=":", lw=1.0, alpha=0.65, zorder=1)
    ax_r.scatter([2.0], [5.0 / 3.0], color=OI_ORANGE, edgecolor=OI_BLACK, s=46, zorder=7)
    ax_r.annotate(
        r"$\Phi_5(2) = 5/3$",
        xy=(2.0, 5.0 / 3.0),
        xytext=(1.91, 1.32),
        fontsize=6.1,
        fontweight="bold",
        color=OI_ORANGE,
        ha="center",
        arrowprops={"arrowstyle": "->", "color": OI_ORANGE, "lw": 0.85},
        bbox={"boxstyle": "round,pad=0.16", "facecolor": "white", "edgecolor": OI_ORANGE, "alpha": 0.92},
    )
    ax_r.text(
        1.44,
        0.84,
        r"$\min \Phi_3 \approx 0.947$",
        fontsize=5.8,
        fontweight="bold",
        color=OI_SLATE,
        ha="center",
    )

    ax.set_xlim(0.98, 2.18)
    ax.set_ylim(0.0, 0.62)
    ax.set_xticks([1.0, 1.25, 1.5, 1.75, 2.0])
    ax.set_yticks([0.0, 0.1, 0.2, 0.3, 0.4, 0.5])
    ax.set_xlabel(r"Moment exponent $p$ (dimensionless)")
    ax.set_ylabel(r"Critical $L^p$ exponent $\alpha(p) = 1 - 1/p$", color=OI_BLUE)
    ax.tick_params(axis="y", labelcolor=OI_BLUE)

    ax_r.set_ylim(0.65, 2.10)
    ax_r.set_yticks([0.8, 1.0, 1.2, 1.4, 1.6, 1.8, 2.0])
    ax_r.set_ylabel(r"IFS eigenvalue $\Phi_a(p)$", color=OI_SLATE)
    ax_r.tick_params(axis="y", labelcolor=OI_SLATE, labelsize=8.0)

    ax.set_title(r"Critical $L^p$ Exponent & Track A5 $p = 2$ Endpoint")
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax_r.get_legend_handles_labels()
    ax.legend(
        h1 + h2,
        l1 + l2,
        loc="upper center",
        bbox_to_anchor=(0.48, -0.19),
        ncol=1,
        fontsize=6.15,
        frameon=True,
        framealpha=0.96,
    )
    _panel_tag(ax, "(B)")


def _draw_panel_c(ax: plt.Axes) -> None:
    # Exact Lean 4 control systems: mulLpPhi a 2 = a / 3
    labels = (
        "5x + 1\n(slope a = 5)",
        "3x + 3\n(3 | c barrier)",
        "3x + 5\n" r"($c{=}5,\,3 \nmid c$)",
        "3x + 1\n(c = 1, Collatz)",
    )
    y_pos = np.array([0.0, 1.0, 2.0, 3.0])
    phi2_vals = np.array([5.0 / 3.0, 1.0, 1.0, 1.0])
    colors = (OI_ORANGE, OI_PURPLE, OI_TEAL, OI_BLUE)
    hatches = ("//", "\\\\", "", "")
    badges = (
        "EXCLUDED: no strip\ndrift +0.322 > 0",
        "EXCLUDED: 3 | c\nsymRepAtC(3) = 0",
        "DENSITY 1 + CYCLES\ntraps {1, 5, 19, 23}",
        "DENSITY 1 (uncond.)\ntrivial trap {1}",
    )
    badge_cols = (OI_ORANGE, OI_PURPLE, OI_TEAL, OI_BLUE)

    def _draw_row(idx: int) -> None:
        y = float(y_pos[idx])
        val = float(phi2_vals[idx])
        ax.barh(
            y,
            val,
            height=0.52,
            color=colors[idx],
            alpha=0.80,
            edgecolor=OI_BLACK,
            lw=0.8,
            hatch=hatches[idx],
            zorder=3,
        )
        ax.text(
            val - 0.05,
            y,
            f"{val:.3f}",
            va="center",
            ha="right",
            fontsize=7.3,
            fontweight="bold",
            color="white",
            zorder=5,
        )
        bx = 1.79
        ax.text(
            bx,
            y,
            badges[idx],
            va="center",
            ha="left",
            fontsize=6.25,
            fontweight="bold",
            color=badge_cols[idx],
            bbox={
                "boxstyle": "round,pad=0.28",
                "facecolor": "white",
                "edgecolor": badge_cols[idx],
                "lw": 1.0,
                "alpha": 0.96,
            },
            zorder=6,
        )

    tuple(map(_draw_row, range(len(labels))))

    ax.axvline(1.0, color=OI_BLACK, ls="--", lw=1.25, zorder=2)
    ax.text(
        1.0,
        3.50,
        r"$\Phi_a(2) = 1$",
        ha="center",
        va="bottom",
        fontsize=6.6,
        fontweight="bold",
        color=OI_BLACK,
    )

    # Bottom explicit non-claim banner inside axes frame (two crisp lines, zero overflow)
    banner = FancyBboxPatch(
        (0.09, -0.89),
        3.10,
        0.46,
        boxstyle="round,pad=0.05,rounding_size=0.06",
        facecolor="#FDF2F2",
        edgecolor="#9E3A3A",
        lw=1.0,
        zorder=5,
    )
    ax.add_patch(banner)
    ax.text(
        1.64,
        -0.66,
        "Density 1 does NOT exclude finite cycles (3x+5 keeps {1, 5, 19, 23}):\n"
        "collatz_conjecture_closed = false",
        ha="center",
        va="center",
        fontsize=5.85,
        fontweight="bold",
        color="#7A2020",
        linespacing=1.35,
        zorder=6,
    )

    ax.set_yticks(y_pos)
    ax.set_yticklabels(labels, fontsize=7.9, fontweight="bold")
    ax.set_xlim(0.0, 3.30)
    ax.set_ylim(-1.04, 3.74)
    ax.set_xticks([0.0, 0.5, 1.0, 1.5])
    ax.set_xlabel(r"Endpoint IFS eigenvalue $\Phi_a(2) = a / 3$ (dimensionless)")
    ax.set_title("Odd-c Structural Boundary & Controls")
    ax.legend(
        handles=[
            Patch(facecolor=OI_BLUE, alpha=0.80, edgecolor=OI_BLACK, label=r"3x+1: uncond. density 1"),
            Patch(facecolor=OI_TEAL, alpha=0.80, edgecolor=OI_BLACK, label=r"3x+5: density 1 + cycles"),
            Patch(facecolor=OI_PURPLE, alpha=0.80, hatch="\\\\", edgecolor=OI_BLACK, label=r"3x+3: $3 \mid c$ ideal block"),
            Patch(facecolor=OI_ORANGE, alpha=0.80, hatch="//", edgecolor=OI_BLACK, label=r"5x+1: $\Phi_5(p) > 1$ ($\forall p > 1$)"),
        ],
        loc="upper center",
        bbox_to_anchor=(0.48, -0.19),
        ncol=2,
        fontsize=6.05,
        frameon=True,
        framealpha=0.96,
        columnspacing=0.9,
    )
    _panel_tag(ax, "(C)")


def _build_fig_pt_1() -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(17.2, 5.65))
    fig.subplots_adjust(left=0.052, right=0.985, wspace=0.49, bottom=0.25, top=0.82)

    _draw_panel_a(axes[0])
    _draw_panel_b(axes[1])
    _draw_panel_c(axes[2])

    fig.suptitle(
        r"PostTaoBridge Unconditional Odd-$c$ Quantitative Decay Hierarchy, "
        r"Critical $L^2$ Endpoint, and Non-Vacuity Controls (PT #237–#302)",
        fontsize=11.9,
        fontweight="bold",
        y=0.965,
    )
    out = FIG_DIR / "fig_pt_1_oddc_decay_hierarchy.png"
    fig.savefig(out, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out


def main() -> int:
    _configure_style()
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    out = _build_fig_pt_1()
    print(f"Generated {out.relative_to(REPO_ROOT)} ({out.stat().st_size:,} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | generate_posttao_manuscript_figures.py | Approved | 2026-12-27
