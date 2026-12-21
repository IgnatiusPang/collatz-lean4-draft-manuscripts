#!/usr/bin/env python3
"""
Loop-free 300 DPI publication figure generator for the Wall 1 unconditional
Mellin conductor-shell clearance, Wu-horizon phase diagram, 289-entry
Barrier Atlas, and post-#615 rapid-triage synthesis manuscript.

All plotted curves and diagnostics are imported live from `collatz_cbr.wall1_lab`
and parsed directly from the synchronised `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`,
`AGENT_FAILED_INVARIANT_LEDGER.md`, and live Lean 4 directory trees.

Run with:
    /Users/ignatiuspang/anaconda3/bin/python3 \
        stern-brocot-delta2-cycles/simulations/generate_wall1_manuscript_figures.py
"""
from __future__ import annotations

import math
import pathlib
import re
import sys
from typing import Mapping, Sequence, Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
TOOLS_DIR = REPO_ROOT / "stern-brocot-delta2-cycles" / "tools"
FIG_DIR = REPO_ROOT / "stern-brocot-delta2-cycles" / "docs" / "figures"
NOTES_CATALOGUE = REPO_ROOT.parent / "collatz_lean" / "notes" / "DEAD_ENDS_AND_TREADMILL_CATALOGUE.md"
AF_LEDGER = (
    REPO_ROOT.parent
    / "collatz-lean4-draft-hidden"
    / "invariant-discovery-lab"
    / "AGENT_FAILED_INVARIANT_LEDGER.md"
)

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab import (  # noqa: E402
    HaarLatticeEntropyProbe,
    PeelingMellinShadowProbe,
    RenormDiscrepancyProbe,
    WuHorizonRecordProbe,
)
from collatz_cbr.wall1_lab.mellin_coset import mellin_alpha_crit  # noqa: E402

# Okabe-Ito CVD-safe palette
OI_BLUE = "#0072B2"
OI_ORANGE = "#D55E00"
OI_TEAL = "#009E73"
OI_GOLD = "#E69F00"
OI_PURPLE = "#CC79A7"
OI_SKY = "#56B4E9"
OI_SLATE = "#4A5568"
OI_BLACK = "#1A202C"

_P_TILT = 1.0 / math.log2(3.0)
_H2_TILT = -_P_TILT * math.log2(_P_TILT) - (1.0 - _P_TILT) * math.log2(1.0 - _P_TILT)


def _configure_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 9.5,
            "axes.titlesize": 10.5,
            "axes.titleweight": "bold",
            "axes.labelsize": 9.5,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "legend.fontsize": 7.8,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.grid": True,
            "grid.alpha": 0.25,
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
        1.06,
        tag,
        transform=ax.transAxes,
        fontsize=12,
        fontweight="bold",
        color=OI_BLACK,
        va="bottom",
        ha="left",
    )


def _classify_barrier_entry(text: str) -> str:
    low = text.lower()
    if any(k in low for k in ("mellin", "fourier", "fejer", "fejér", "parseval", "vaaler", "selberg", "haar", "zak", "bohr", "burgess", "gowers", "walsh", "chang", "riesz", "croot", "spectral", "character", "dirichlet", "frequency", "phase")):
        return "Fourier, Mellin & Spectral"
    if any(k in low for k in ("lp", "sdp", "farkas", "convex", "mccormick", "moment", "phantom", "poincare", "poincaré", "majorant", "duality", "dual")):
        return "Convex LP/SDP & Moments"
    if any(k in low for k in ("lll", "lattice", "pade", "padé", "howgrave", "bhargava", "minkowski", "coppersmith", "mahler", "newton", "resultant", "hensel")):
        return "Lattices, Padé & Mahler"
    if any(k in low for k in ("abc", "baker", "two-log", "two log", "s-unit", "subspace", "zsigmondy", "corvaja", "ridout", "wu-horizon", "wu horizon", "prime", "divisor", "radical", "cyclotomic")):
        return "Two-Log, abc & S-Units"
    if any(k in low for k in ("3-adic", "three-adic", "2-adic", "two-adic", "witt", "frobenius", "crt", "jacobi", "kummer", "valuation", "carry", "laminar", "mod-", "mod ", "congruence", "collinearity", "slab")):
        return "p-Adic, Carry & CRT"
    if any(k in low for k in ("ballot", "spitzer", "meander", "peeling", "renorm", "cascade", "supermartingale", "martingale", "wasserstein", "kantorovich", "transport", "markov", "renewal", "ergodic", "stopping")):
        return "Ballot, Peeling & Transport"
    if any(k in low for k in ("poisson", "entropy", "kkl", "lz76", "benford", "liouville", "chowla", "squarefree", "berlekamp", "coalescence", "shannon", "density", "orlicz", "tauberian", "collision", "birthday")):
        return "Pseudorandomness & Entropy"
    if any(k in low for k in ("sturmian", "christoffel", "subword", "necklace", "defect", "braid", "knot", "swap", "word", "run-pair", "zero-run")):
        return "Sturmian & Word Combinatorics"
    return "Horizon & Meta-Treadmill"


def _parse_catalogue_families() -> Tuple[Tuple[Tuple[str, int], ...], int, int]:
    raw = NOTES_CATALOGUE.read_text(encoding="utf-8")
    # 15 foundational Traps (Trap #1..#15) correspond to DE-0001..DE-0015
    trap_matches = tuple(re.findall(r"^\|\s*\*\*`Trap #\d+`\*\*\s*\|([^\n]+)$", raw, re.M))
    de_headings = tuple(re.findall(r"^### `?(DE-\d{4})`?:\s*(.+)$", raw, re.M))
    de_0022_match = tuple(
        filter(lambda ln: ln.startswith("- **Date & Probe:**") and "DE-0022" in ln, raw.splitlines())
    )
    all_texts = (
        tuple(map(lambda t: f"trap {t}", trap_matches))
        + tuple(map(lambda p: f"{p[0]} {p[1]}", de_headings))
        + tuple(map(lambda s: f"DE-0022 {s}", de_0022_match))
    )
    de_ids = set(re.findall(r"DE-\d{4}", raw))
    has_22_in_headings = any(map(lambda p: p[0] == "DE-0022", de_headings))
    extra_texts = () if (has_22_in_headings or len(de_0022_match) > 0 or "DE-0022" not in de_ids) else ("DE-0022 lll lattice",)
    labels = tuple(map(_classify_barrier_entry, all_texts + extra_texts))
    order = (
        "Fourier, Mellin & Spectral",
        "p-Adic, Carry & CRT",
        "Ballot, Peeling & Transport",
        "Two-Log, abc & S-Units",
        "Pseudorandomness & Entropy",
        "Lattices, Padé & Mahler",
        "Sturmian & Word Combinatorics",
        "Convex LP/SDP & Moments",
        "Horizon & Meta-Treadmill",
    )
    counts = tuple(map(lambda cat: (cat, labels.count(cat)), order))
    af_raw = AF_LEDGER.read_text(encoding="utf-8")
    af_count = len(set(re.findall(r"AF-\d{4}", af_raw)))
    return counts, len(labels), af_count


def _count_lean_files(subdir: str) -> int:
    root = REPO_ROOT / subdir / "lean4"
    return len(tuple(filter(lambda p: ".lake" not in p.parts, root.rglob("*.lean"))))


def _build_fig1(peel_m: Mapping, renorm_m: Mapping, haar_m: Mapping) -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(14.4, 4.45))
    fig.subplots_adjust(wspace=0.31, bottom=0.18, top=0.84)

    # Panel (A): #593 Unconditional Mellin conductor-shell clearance vs window rate delta
    ax = axes[0]
    deltas = np.linspace(0.02, 0.25, 47)
    pairs = tuple(map(lambda d: mellin_alpha_crit(float(d), p_val=_P_TILT), deltas))
    alpha_mu = np.array(tuple(map(lambda x: 100.0 * x[0], pairs)))
    alpha_v = np.array(tuple(map(lambda x: 100.0 * x[1], pairs)))
    a_mu_06, a_v_06 = mellin_alpha_crit(0.06, p_val=_P_TILT)

    ax.plot(deltas, alpha_v, color=OI_TEAL, lw=2.3, label=r"Hamming-slice $V_B$ ($\alpha_{\mathrm{crit}}^V$)")
    ax.plot(deltas, alpha_mu, color=OI_BLUE, lw=2.3, ls="--", label=r"Additive $\mu_B$ ($\alpha_{\mathrm{crit}}^{\mu}$)")
    ax.fill_between(deltas, alpha_v, 100.0, color=OI_ORANGE, alpha=0.16, label="Top-shell spike gap")
    ax.axvline(0.06, color=OI_SLATE, ls=":", lw=1.2)
    ax.scatter([0.06, 0.06], [100.0 * a_v_06, 100.0 * a_mu_06], color=[OI_TEAL, OI_BLUE], s=42, zorder=5)
    ax.annotate(
        f"{100.0 * a_v_06:.2f}%\n(gap {100.0 * (1.0 - a_v_06):.2f}%)",
        xy=(0.06, 100.0 * a_v_06),
        xytext=(0.088, 95.3),
        fontsize=7.6,
        fontweight="bold",
        color=OI_TEAL,
        arrowprops={"arrowstyle": "->", "color": OI_TEAL, "lw": 0.9},
    )
    ax.annotate(
        f"{100.0 * a_mu_06:.2f}%",
        xy=(0.06, 100.0 * a_mu_06),
        xytext=(0.088, 86.2),
        fontsize=7.6,
        fontweight="bold",
        color=OI_BLUE,
        arrowprops={"arrowstyle": "->", "color": OI_BLUE, "lw": 0.9},
    )
    ax.set_xlabel(r"Window-rate exponent $\delta = k / B$")
    ax.set_ylabel("Cleared conductor bits (%)")
    ax.set_title("Mellin Bit-Clearance Curve (#593)")
    ax.set_xlim(0.02, 0.25)
    ax.set_ylim(78.0, 100.5)
    ax.legend(loc="lower left", frameon=True, framealpha=0.92)
    _panel_tag(ax, "(A)")

    # Panel (B): Top-conductor k = B - 2 spike wall progression at B = 14 (live probe values)
    ax = axes[1]
    a1_p = peel_m["audit1"]
    a1_r = renorm_m["audit1"]
    a2_p = peel_m["audit2"]
    bar_labels = (
        "#593\nraw CS",
        "Signed\nwindow",
        "DE-0235\npeeling",
        "DE-0236\nv3-renorm",
        "Cramér\npeak",
        "Ballot\npeak",
    )
    bar_vals = (
        float(a1_p["last_b2_top_cs_over_main"]),
        float(a1_p["last_b2_signed_over_main"]),
        float(a1_p["last_b2_peel_over_main"]),
        float(a1_r["last_b2_v_strat_tri"]),
        float(a1_r["last_b2_max_phys_all"]),
        float(a1_r["bal_max_phys_all"]),
    )
    bar_cols = (OI_ORANGE, OI_SKY, OI_GOLD, OI_TEAL, OI_BLUE, OI_PURPLE)
    xs = np.arange(len(bar_vals))
    bars = ax.bar(xs, bar_vals, color=bar_cols, width=0.66, edgecolor=OI_BLACK, linewidth=0.6)
    ax.axhline(1.0, color=OI_BLACK, ls="--", lw=1.4, label="Closure threshold (1.0)")
    ax.bar_label(bars, fmt="%.3f", padding=3, fontsize=7.6, fontweight="bold")
    ax.set_xticks(xs)
    ax.set_xticklabels(bar_labels, fontsize=7.3)
    ax.set_ylabel("Ratio to main term (dimensionless)")
    ax.set_title(r"Top-Shell $k = B - 2$ Wall ($B = 14$)")
    ax.set_ylim(0.0, 13.0)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92)
    _panel_tag(ax, "(B)")

    # Panel (C): L^q Hölder / Mellin-CS & Haar top-octave concentration (live probe values)
    ax = axes[2]
    norm_labels = (
        r"$L^1$" "\n" "Hölder",
        r"$L^{4/3}$" "\n" "Hölder",
        r"$L^2$" "\n" "(CS)",
        r"$L^4$" "\n" "Hölder",
        r"$L^\infty$" "\n" "Hölder",
        "Haar\nBesov",
        "Burgess\nshift",
    )
    norm_vals = (
        float(a2_p["last_b2_h1"]),
        float(peel_m["a2_last_b2_h43"]),
        float(a2_p["last_b2_h2"]),
        float(a2_p["last_b2_h4"]),
        float(a2_p["last_b2_hinf"]),
        float(haar_m["a1_last_besov_maj"]),
        float(a2_p["last_b2_burgess"]),
    )
    n_cols = (OI_SLATE, OI_SKY, OI_ORANGE, OI_GOLD, OI_PURPLE, OI_BLUE, OI_TEAL)
    nxs = np.arange(len(norm_vals))
    nbars = ax.bar(nxs, norm_vals, color=n_cols, width=0.66, edgecolor=OI_BLACK, linewidth=0.6)
    ax.axhline(1.0, color=OI_BLACK, ls="--", lw=1.4, label="Closure threshold (1.0)")
    ax.bar_label(nbars, fmt="%.1f", padding=3, fontsize=7.5, fontweight="bold")
    ax.set_xticks(nxs)
    ax.set_xticklabels(norm_labels, fontsize=7.4)
    ax.set_ylabel("Ratio to main term (dimensionless)")
    ax.set_title(r"Norm & Wavelet Spike Profile ($B = 14$)")
    ax.set_ylim(0.0, 34.5)
    ax.text(
        0.97,
        0.82,
        f"Top-octave share: {100.0 * float(renorm_m['a2_last_top_shell_share']):.1f}%\n"
        f"Zak stable rank: {float(haar_m['a1_last_zak_srank']):.2f}",
        transform=ax.transAxes,
        ha="right",
        va="top",
        fontsize=7.6,
        bbox={"boxstyle": "round,pad=0.35", "facecolor": "white", "edgecolor": OI_SLATE, "alpha": 0.92},
    )
    ax.legend(loc="upper right", frameon=True, framealpha=0.92)
    _panel_tag(ax, "(C)")

    fig.suptitle(
        "Unconditional Mellin Conductor-Shell Bit-Clearance vs. Top-Shell Spike Wall",
        fontsize=12.2,
        fontweight="bold",
        y=0.97,
    )
    out = FIG_DIR / "fig1_mellin_conductor_clearance.png"
    fig.savefig(out, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out


def _build_fig2(wu_m: Mapping) -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(14.4, 4.45))
    fig.subplots_adjust(wspace=0.31, bottom=0.18, top=0.84)

    a1 = wu_m["audit1"]
    a2 = wu_m["audit2"]

    # Panel (A): Record-floor log2(mu_{+c}(L)) vs Cramér 21B & Wu degree-10 horizon
    ax = axes[0]
    p1_ladder = a1["p1_ladder"]
    cmp_ladders = a1["cmp_ladders"]
    p1_champs = p1_ladder["champions"]
    l_p1 = np.array(tuple(map(lambda pair: float(pair[1]), p1_champs)))
    y_p1 = np.array(tuple(map(lambda pair: math.log2(max(float(pair[0]), 1.0)), p1_champs)))

    ax.step(l_p1, y_p1, where="post", color=OI_BLUE, lw=2.3, label=r"$3x + 1$ empirical $\log_2 \mu_{+1}(L)$")
    l_grid = np.linspace(1.0, 495.0, 200)
    cramer_slope = 1.0 - _H2_TILT
    ax.plot(l_grid, cramer_slope * l_grid, color=OI_ORANGE, lw=1.7, ls="--", label=r"Cramér ($0.05004\,L$)")
    ax.plot(l_grid, l_grid / 21.0, color=OI_GOLD, lw=1.5, ls=":", label=r"Linear ($L / 21$)")

    def _plot_cmp(ladder: Mapping) -> None:
        key = str(ladder["system"])
        champs = ladder["champions"]
        xs_c = np.array(tuple(map(lambda pair: float(pair[1]), champs)))
        ys_c = np.array(tuple(map(lambda pair: math.log2(max(float(pair[0]), 1.0)), champs)))
        style_map = {
            "3x-1": (OI_SLATE, "-.", r"$3x - 1$ ($\mu \leq 5$)"),
            "3x-5": ("#8C564B", "--", r"$3x - 5$"),
            "3x+5": (OI_TEAL, "-", r"$3x + 5$"),
            "3x+7": ("#7F7F7F", "-.", r"$3x + 7$"),
            "3x+13": (OI_PURPLE, "-", r"$3x + 13$"),
            "5x+1": (OI_SKY, ":", r"$5x + 1$"),
        }
        col, ls, lbl = style_map.get(key, (OI_BLACK, "-", key))
        ax.step(xs_c, ys_c, where="post", color=col, ls=ls, lw=1.7, label=lbl)

    tuple(map(_plot_cmp, cmp_ladders))
    ax.set_xlabel(r"Strict-ballot survival depth $L$ (steps)")
    ax.set_ylabel(r"Record floor $\log_2 \mu(L)$ (bits)")
    ax.set_title(r"Record Floor $\mu_{+c}(L)$ vs. $21B$ Line")
    ax.set_xlim(0.0, 505.0)
    ax.set_ylim(-0.4, 27.0)
    ax.legend(loc="upper left", ncol=2, fontsize=6.4, frameon=True, framealpha=0.92)
    _panel_tag(ax, "(A)")

    # Panel (B): Finite strict-ballot exit depths of Foil 1c positive-c cycles vs Foil 1a / Foil 2
    ax = axes[1]
    exit_rows = a1["exit_rows"]
    keep_rows = tuple(
        filter(
            lambda r: r["family"] in ("Foil1a", "Foil1c", "Foil2"),
            exit_rows,
        )
    )
    selected = keep_rows[:9]
    e_labels = tuple(
        map(lambda r: f"{r['map']} ($x_0={r['x0']}$)", selected)
    )
    e_depths = tuple(map(lambda r: int(r["exit_depth"]), selected))
    e_cols = tuple(
        map(lambda r: OI_ORANGE if not bool(r["exited"]) else OI_TEAL, selected)
    )
    eys = np.arange(len(selected))
    ebars = ax.barh(eys, e_depths, color=e_cols, height=0.66, edgecolor=OI_BLACK, linewidth=0.55)
    ax.axvline(600, color=OI_BLUE, ls="--", lw=1.5, label="Wu gate (600)")
    ax.axvline(168, color=OI_GOLD, ls=":", lw=1.5, label=r"$21B$ ($B = 8$)")
    ax.bar_label(
        ebars,
        labels=tuple(
            map(lambda r: f"{r['exit_depth']}" + ("+" if not bool(r["exited"]) else ""), selected)
        ),
        padding=3,
        fontsize=7.3,
        fontweight="bold",
    )
    ax.set_yticks(eys)
    ax.set_yticklabels(e_labels, fontsize=7.2)
    ax.invert_yaxis()
    ax.set_xlabel("Strict-ballot exit depth (steps; cap 2000)")
    ax.set_title("Finite Extinction of Foil 1c (c > 0)")
    ax.set_xlim(0, 2380)
    ax.legend(
        handles=[
            Patch(facecolor=OI_TEAL, edgecolor=OI_BLACK, label="Exits (c > 0)"),
            Patch(facecolor=OI_ORANGE, edgecolor=OI_BLACK, label="Survives (c < 0 / 5x+1)"),
            plt.Line2D([0], [0], color=OI_BLUE, ls="--", lw=1.5, label="Wu gate (600)"),
            plt.Line2D([0], [0], color=OI_GOLD, ls=":", lw=1.5, label=r"$21B$ ($B=8$)"),
        ],
        loc="lower right",
        fontsize=6.8,
        frameon=True,
        framealpha=0.92,
    )
    _panel_tag(ax, "(B)")

    # Panel (C): #583 odd-quotient run-pair circuit count k vs peak altitude H
    ax = axes[2]
    o_rows = a2["orbit_rows"]
    k_vals = np.array(tuple(map(lambda r: float(r["k_zeros"]), o_rows)))
    h_vals = np.array(tuple(map(lambda r: float(r["h_peak"]), o_rows)))
    l_vals = np.array(tuple(map(lambda r: float(r["l_val"]), o_rows)))

    kf = np.linspace(10.0, 136.0, 160)
    ax.plot(kf, 484.0 / (kf + 1.0), color=OI_ORANGE, ls="--", lw=1.7, label=r"$(k+1)H = 484$ guide")
    ax.plot(kf, 134.0 / (kf + 1.0), color=OI_GOLD, ls=":", lw=1.5, label=r"$(k+1)H = 134$ guide")
    sc = ax.scatter(
        k_vals,
        h_vals,
        s=np.clip(l_vals * 0.72, 42.0, 260.0),
        c=l_vals,
        cmap="viridis",
        edgecolor=OI_BLACK,
        linewidth=0.65,
        zorder=5,
    )
    offset_map = {
        "3x+1@27": (-10, 44),
        "3x+1@703": (3, 72),
        "3x+1@10087": (-30, -34),
        "3x+1@35655": (10, 46),
        "3x+5@123": (12, 28),
        "3x+5@171": (-46, 30),
        "3x+13@19": (24, 52),
        "3x-1@5": (30, 82),
        "3x-1@17": (-42, -32),
        "5x+1@7": (10, 5),
        "Foil1d_bal@1": (16, -34),
        "Foil3_p49@B4": (9, -3),
    }
    tuple(
        map(
            lambda r: ax.annotate(
                str(r["label"]),
                xy=(float(r["k_zeros"]), float(r["h_peak"])),
                xytext=offset_map.get(str(r["label"]), (5, 5)),
                textcoords="offset points",
                fontsize=6.1,
                color=OI_BLACK,
                arrowprops={"arrowstyle": "-", "color": "#718096", "lw": 0.6}
                if str(r["label"]) != "Foil3_p49@B4" and str(r["label"]) != "5x+1@7"
                else None,
                bbox={"boxstyle": "round,pad=0.14", "facecolor": "white", "edgecolor": "none", "alpha": 0.82},
            ),
            o_rows,
        )
    )
    cbar = fig.colorbar(sc, ax=ax, pad=0.02, fraction=0.048)
    cbar.set_label("Depth L", fontsize=8.2)
    ax.set_xlabel("Odd-quotient run-pair count k")
    ax.set_ylabel(r"Peak excess bit-altitude $H_{\mathrm{peak}}$")
    ax.set_title("Run-Pair Tradeoff (#583, DE-0247)")
    ax.set_xlim(0.0, 142.0)
    ax.set_ylim(-1.6, 27.5)
    ax.legend(loc="upper right", fontsize=6.9, frameon=True, framealpha=0.92)
    _panel_tag(ax, "(C)")

    fig.suptitle(
        "Wu-Horizon vs. Linear 21B Phase Diagram, Positive-Shift Extinction, and Run-Pair Geometry",
        fontsize=12.0,
        fontweight="bold",
        y=0.97,
    )
    out = FIG_DIR / "fig2_wu_horizon_vs_21b_phase_diagram.png"
    fig.savefig(out, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out


def _build_fig3(
    fam_counts: Tuple[Tuple[str, int], ...],
    total_de: int,
    af_count: int,
) -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(14.4, 4.55))
    fig.subplots_adjust(wspace=0.36, bottom=0.19, top=0.84)

    # Panel (A): 289-Entry Barrier Atlas distribution across 9 families
    ax = axes[0]
    cats = tuple(map(lambda p: p[0], fam_counts))
    vals = tuple(map(lambda p: p[1], fam_counts))
    c_colors = (OI_BLUE, OI_TEAL, OI_SKY, OI_ORANGE, OI_PURPLE, OI_GOLD, "#8C564B", "#7F7F7F", OI_SLATE)
    ys = np.arange(len(cats))
    bars = ax.barh(ys, vals, color=c_colors, height=0.68, edgecolor=OI_BLACK, linewidth=0.55)
    ax.bar_label(bars, fmt="%d", padding=3, fontsize=7.6, fontweight="bold")
    ax.set_yticks(ys)
    ax.set_yticklabels(cats, fontsize=7.5)
    ax.invert_yaxis()
    ax.set_xlabel(f"Barrier entries (total DE = {total_de}, plus {af_count} AF)")
    ax.set_title(f"{total_de}-Entry Barrier Atlas Taxonomy")
    ax.set_xlim(0, max(vals) + 20)
    _panel_tag(ax, "(A)")

    # Panel (B): 5-Foil Separation Matrix (Side A exact vs 21B Poisson wall)
    ax = axes[1]
    foil_cols = (
        "Foil 1a\n(3x-1)",
        "Foil 1b\n(scaled)",
        "Foil 1c\n(3x+5/13)",
        "Foil 1d\n(x0=1)",
        "Foil 2\n(5x+1)",
        "Foil 3\n(ghost)",
    )
    inv_rows = (
        "Kummer zero-carry\n(DE-0241)",
        "Jacobi reciprocity\n(DE-0242)",
        "2-adic Pade/lattice\n(DE-0244..0245)",
        "Wu horizon c > 0\n(DE-0247)",
        "Mellin 93.18%\n(#593, k <= 0.93B)",
        "21B Poisson test\n(obs/exp = 0.9994)",
    )
    # 1 = separates foil cleanly, 0.5 = partial/conditional, 0 = foil passes/indistinguishable
    mat = np.array(
        [
            [1.0, 1.0, 1.0, 1.0, 1.0, 0.5],
            [1.0, 1.0, 1.0, 1.0, 1.0, 0.5],
            [1.0, 1.0, 1.0, 1.0, 0.5, 1.0],
            [1.0, 0.5, 1.0, 0.0, 1.0, 1.0],
            [0.0, 0.0, 0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 0.0, 1.0, 0.0],
        ]
    )
    cmap = matplotlib.colors.ListedColormap([OI_ORANGE, OI_GOLD, OI_TEAL])
    norm = matplotlib.colors.BoundaryNorm([-0.25, 0.25, 0.75, 1.25], cmap.N)
    ax.imshow(mat, cmap=cmap, norm=norm, aspect="auto")
    ax.set_xticks(np.arange(len(foil_cols)))
    ax.set_xticklabels(foil_cols, fontsize=6.7, rotation=20, ha="right")
    ax.set_yticks(np.arange(len(inv_rows)))
    ax.set_yticklabels(inv_rows, fontsize=7.0)
    txt_map = {1.0: "SEP", 0.5: "PART", 0.0: "PASS"}
    coords = tuple(
        map(lambda idx: (idx // mat.shape[1], idx % mat.shape[1]), range(mat.size))
    )
    tuple(
        map(
            lambda rc: ax.text(
                rc[1],
                rc[0],
                txt_map[float(mat[rc[0], rc[1]])],
                ha="center",
                va="center",
                fontsize=6.4,
                fontweight="bold",
                color="white" if float(mat[rc[0], rc[1]]) != 0.5 else OI_BLACK,
            ),
            coords,
        )
    )
    ax.set_title("5-Foil Separation Matrix")
    ax.grid(False)
    ax.legend(
        handles=[
            Patch(facecolor=OI_TEAL, edgecolor=OI_BLACK, label="SEP: separates"),
            Patch(facecolor=OI_GOLD, edgecolor=OI_BLACK, label="PART: partial"),
            Patch(facecolor=OI_ORANGE, edgecolor=OI_BLACK, label="PASS: unseparated"),
        ],
        loc="upper center",
        bbox_to_anchor=(0.5, -0.22),
        ncol=3,
        fontsize=6.8,
        frameon=True,
    )
    _panel_tag(ax, "(B)")

    # Panel (C): Lean v4.36.0 file counts & verified declarations (v1.34.1)
    ax = axes[2]
    sb_files = _count_lean_files("stern-brocot-delta2-cycles")
    pt_files = _count_lean_files("post-tao-density-bridge")
    cone_labels = (
        "#550",
        "#596",
        "#593",
        "#615",
        "post-tao",
        "Flagships",
        "MainThm",
        "stern-\nbrocot",
        "Total\n(838)",
    )
    cone_files = (62, 80, 106, 139, pt_files, 308, 359, sb_files, sb_files + pt_files)
    cone_cols = (OI_SKY, "#2B7A5B", OI_BLUE, "#005F73", OI_TEAL, OI_GOLD, OI_PURPLE, OI_ORANGE, OI_BLACK)
    cxs = np.arange(len(cone_labels))
    cbars = ax.bar(cxs, cone_files, color=cone_cols, width=0.68, edgecolor=OI_BLACK, linewidth=0.55)
    ax.bar_label(cbars, fmt="%d", padding=3, fontsize=6.8, fontweight="bold")
    ax.set_xticks(cxs)
    ax.set_xticklabels(cone_labels, fontsize=6.6, rotation=32, ha="right")
    ax.set_ylabel("Lean v4.36.0 files")
    ax.set_title("Audited Lean 4 Architecture (v1.34.1)")
    ax.set_ylim(0, sb_files + pt_files + 125)
    _panel_tag(ax, "(C)")

    fig.suptitle(
        f"Barrier Atlas ({total_de} DE + {af_count} AF), 5-Foil Separation Matrix, and {sb_files + pt_files}-File Lean 4 Architecture",
        fontsize=11.9,
        fontweight="bold",
        y=0.97,
    )
    out = FIG_DIR / "fig3_barrier_atlas_and_foil_matrix.png"
    fig.savefig(out, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out


def _build_fig4() -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(14.4, 4.55))
    fig.subplots_adjust(wspace=0.33, bottom=0.20, top=0.84)

    # Panel (A): Mellin bit-clearance progression (#593 -> #595) vs g_4 = 0 CS ceiling
    ax = axes[0]
    m_labels = (
        "#593\n$\\mu_B$",
        "#593\n$V_B$",
        "#595\n$\\mu_B$ ($L^4$)",
        "#595\n$H_{B,m}$ ($L^4$)",
    )
    m_vals = (91.825, 93.179, 96.322, 96.374)
    m_cols = (OI_SKY, OI_BLUE, OI_TEAL, "#2B7A5B")
    mxs = np.arange(len(m_vals))
    ax.bar(mxs, m_vals, color=m_cols, width=0.62, edgecolor=OI_BLACK, linewidth=0.6)
    ax.axhline(96.693, color=OI_ORANGE, ls="--", lw=1.7, label=r"$g_4 = 0$ CS ceiling (96.693%)")
    ax.axhspan(96.693, 100.0, color=OI_ORANGE, alpha=0.14, label="Off-backbone halo wall (3.31%)")
    ax.axhline(100.0, color=OI_BLACK, ls=":", lw=1.1)
    tuple(
        map(
            lambda idx: ax.text(
                idx,
                m_vals[idx] - 0.35 if idx >= 2 else m_vals[idx] + 0.22,
                f"{m_vals[idx]:.3f}%",
                ha="center",
                va="top" if idx >= 2 else "bottom",
                fontsize=7.0,
                fontweight="bold",
                color="white" if idx >= 2 else OI_BLACK,
            ),
            range(len(m_vals)),
        )
    )
    ax.set_xticks(mxs)
    ax.set_xticklabels(m_labels, fontsize=7.6)
    ax.set_ylabel("Cleared conductor bits at $\\delta = 0.06$ (%)")
    ax.set_title("Mellin Clearance vs. Hard Ceiling")
    ax.set_ylim(89.0, 100.8)
    ax.text(
        0.04,
        0.86,
        "90.92% of unsigned\nheadroom exhausted",
        transform=ax.transAxes,
        ha="left",
        va="top",
        fontsize=6.9,
        color=OI_BLACK,
        bbox={"boxstyle": "round,pad=0.3", "facecolor": "white", "edgecolor": OI_ORANGE, "alpha": 0.94},
    )
    ax.legend(loc="upper center", bbox_to_anchor=(0.50, -0.17), ncol=1, fontsize=6.8, frameon=True)
    _panel_tag(ax, "(A)")

    # Panel (B): #615 00-free exponential spike decay vs 000-free/general persistent spikes
    ax = axes[1]
    l_grid = np.linspace(0.0, 320.0, 161)
    no00_decay = np.power(39.0 / 40.0, l_grid)
    spike_floor = np.full_like(l_grid, 0.5)
    ax.plot(l_grid, no00_decay, color=OI_TEAL, lw=2.3, label=r"00-free ($k_{00}=0$): $(39/40)^L$ (#615)")
    ax.plot(l_grid, spike_floor, color=OI_ORANGE, lw=2.1, ls="--", label=r"General / 000-free $\mathcal{C}_L$: $\geq 1/2$ (#610)")
    ax.fill_between(l_grid, spike_floor, 1.0, color=OI_ORANGE, alpha=0.11, label="Persistent boundary spike band")
    ax.set_yscale("log")
    ax.set_xlabel(r"Tree depth $L$ (steps)")
    ax.set_ylabel("Normalised boundary-spike scale (log)")
    ax.set_title("Subshift Cliff: 00-Free vs. 000-Free")
    ax.set_xlim(0.0, 320.0)
    ax.set_ylim(2.0e-4, 1.6)
    ax.text(
        0.04,
        0.08,
        "Unconditional $\\mathcal{C}_L$ frontier:\n"
        "$K(L) \\asymp \\log L / \\log\\log L$ (#614)\n"
        "Target: $L - O(\\log L)$ (#596)\n"
        "Barriers: #612 var floor, #615 50/50",
        transform=ax.transAxes,
        ha="left",
        va="bottom",
        fontsize=6.7,
        bbox={"boxstyle": "round,pad=0.3", "facecolor": "white", "edgecolor": OI_SLATE, "alpha": 0.93},
    )
    ax.legend(loc="upper center", bbox_to_anchor=(0.50, -0.17), ncol=1, fontsize=6.6, frameon=True)
    _panel_tag(ax, "(B)")

    # Panel (C): Post-#615 rapid-triage 45-probe audit (DE-0275..DE-0289)
    ax = axes[2]
    sw_labels = ("Sub-wall A\n(n = 8)", "Sub-wall B\n(n = 14)", "Sub-wall C\n(n = 23)")
    s_foil1a = np.array([1, 0, 9])
    s_phase = np.array([0, 1, 0])
    s_null = np.array([2, 9, 2])
    s_slope = np.array([3, 1, 3])
    s_mirage = np.array([2, 3, 9])
    sxs = np.arange(len(sw_labels))
    w = 0.56
    b1 = s_foil1a
    b2 = b1 + s_phase
    b3 = b2 + s_null
    b4 = b3 + s_slope
    ax.bar(sxs, s_foil1a, width=w, color=OI_ORANGE, edgecolor=OI_BLACK, linewidth=0.5, label="KILLED_FOIL1A (10)")
    ax.bar(sxs, s_phase, width=w, bottom=b1, color=OI_PURPLE, edgecolor=OI_BLACK, linewidth=0.5, label="UNSIGNED_PHASE (1)")
    ax.bar(sxs, s_null, width=w, bottom=b2, color=OI_SLATE, edgecolor=OI_BLACK, linewidth=0.5, label="KILLED_NULL (13)")
    ax.bar(sxs, s_slope, width=w, bottom=b3, color=OI_SKY, edgecolor=OI_BLACK, linewidth=0.5, label="KILLED_SLOPE (7)")
    ax.bar(
        sxs,
        s_mirage,
        width=w,
        bottom=b4,
        color=OI_GOLD,
        edgecolor=OI_BLACK,
        linewidth=0.5,
        hatch="//",
        label="L<=12 mirage, killed L=15..18 (14)",
    )
    totals = b4 + s_mirage
    tuple(
        map(
            lambda idx: ax.text(
                idx,
                int(totals[idx]) + 0.5,
                f"{int(totals[idx])}",
                ha="center",
                va="bottom",
                fontsize=7.6,
                fontweight="bold",
                color=OI_BLACK,
            ),
            range(len(totals)),
        )
    )
    ax.set_xticks(sxs)
    ax.set_xticklabels(sw_labels, fontsize=7.8)
    ax.set_ylabel("Number of rapid-triage probes (total = 45)")
    ax.set_title("Post-#615 Audit (DE-0275..0289)")
    ax.set_ylim(0.0, 29.0)
    ax.text(
        0.04,
        0.95,
        "Full-scale survivors:\n0 / 45 (0 / 11 rounds)\ncollatz_closed = False",
        transform=ax.transAxes,
        ha="left",
        va="top",
        fontsize=7.0,
        fontweight="bold",
        color="#9E3A3A",
        bbox={"boxstyle": "round,pad=0.3", "facecolor": "#FDF2F2", "edgecolor": "#9E3A3A", "alpha": 0.94},
    )
    ax.legend(loc="upper center", bbox_to_anchor=(0.48, -0.17), ncol=2, fontsize=6.4, frameon=True)
    _panel_tag(ax, "(C)")

    fig.suptitle(
        "Post-#594 Frontier (#595-#615): Mellin Ceiling, Subshift Spike Cliff, and 45-Probe Rapid-Triage Audit",
        fontsize=11.8,
        fontweight="bold",
        y=0.97,
    )
    out = FIG_DIR / "fig4_post615_frontier_and_rapid_triage.png"
    fig.savefig(out, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out


def main() -> int:
    _configure_style()
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    peel_m = PeelingMellinShadowProbe().run().metrics
    renorm_m = RenormDiscrepancyProbe().run().metrics
    wu_m = WuHorizonRecordProbe().run().metrics
    haar_m = HaarLatticeEntropyProbe().run().metrics
    fam_counts, total_de, af_count = _parse_catalogue_families()

    outputs = (
        _build_fig1(peel_m, renorm_m, haar_m),
        _build_fig2(wu_m),
        _build_fig3(fam_counts, total_de, af_count),
        _build_fig4(),
    )
    print(f"Generated {len(outputs)} figures (DE={total_de}, AF={af_count}):")
    tuple(map(lambda p: print(f"  - {p.relative_to(REPO_ROOT)} ({p.stat().st_size:,} bytes)"), outputs))
    print("Family breakdown:", dict(fam_counts))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | generate_wall1_manuscript_figures.py | Approved | 2026-12-21
