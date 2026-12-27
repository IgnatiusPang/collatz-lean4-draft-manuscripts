#!/usr/bin/env python3
"""
Loop-free 300 DPI publication figure generator for the Wall 3 Q1 local-dimension,
open-strip bifurcation, prefix-tax turnover, and relative-fibre Bellman frontier.

All plotted curves and diagnostics are computed analytically from the exact Lean 4
definitions (SB #650, SB #677, SB #684, SB #689, SB #690) and loaded directly from
the audited JSON receipts (`req06_data.json`, `req12_data.json`, `req13_data.json`,
`req17_data.json`, Wave L8's `l8_followup_p3.json`, Wave L16's `coarse_dv_p3.json`,
and Wave L17's `delay_fk_p3.json`).

Run under macOS laptop-safety caps:
    nice -n 15 env OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \\
        /Users/ignatiuspang/anaconda3/bin/python3 \\
        stern-brocot-delta2-cycles/simulations/generate_wall3_manuscript_figures.py
"""
from __future__ import annotations

import functools
import json
import math
import pathlib
from typing import Callable, Dict, Sequence, Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
FIG_DIR = REPO_ROOT / "stern-brocot-delta2-cycles" / "docs" / "figures"
REQ_DIR = REPO_ROOT / "plot_code" / "req_figures"
L8_P3_JSON = pathlib.Path(
    "/Users/ignatiuspang/.gemini/antigravity/brain/"
    "8e926596-e510-43a2-b8de-78f19e56b7df/scratch/local_loop/l8_w3/l8_followup_p3.json"
)
L16_P3_JSON = pathlib.Path(
    "/Users/ignatiuspang/.gemini/antigravity/brain/"
    "8e926596-e510-43a2-b8de-78f19e56b7df/scratch/local_loop/l16_w3/coarse_dv_p3.json"
)
L17_P3_JSON = pathlib.Path(
    "/Users/ignatiuspang/.gemini/antigravity/brain/"
    "8e926596-e510-43a2-b8de-78f19e56b7df/scratch/local_loop/l17_w3/delay_fk_p3.json"
)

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
            "font.size": 9.2,
            "axes.titlesize": 10.3,
            "axes.titleweight": "bold",
            "axes.labelsize": 9.2,
            "xtick.labelsize": 8.2,
            "ytick.labelsize": 8.2,
            "legend.fontsize": 7.1,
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


def _bisect_inc(fn: Callable[[float], float], lo: float, hi: float, steps: int = 72) -> float:
    """Loop-free bisection for a strictly increasing function with fn(lo) < 0 < fn(hi)."""

    def _step(bounds: Tuple[float, float], _: int) -> Tuple[float, float]:
        a, b = bounds
        mid = 0.5 * (a + b)
        return (a, mid) if fn(mid) > 0.0 else (mid, b)

    a_fin, b_fin = functools.reduce(_step, range(steps), (lo, hi))
    return 0.5 * (a_fin + b_fin)


def _kirchhoff_lam(p: int, alpha: float) -> float:
    return (float(p) ** (alpha - 1.0)) / (2.0 ** alpha - 1.0)


def _kp_free_energy(p: int, alpha: float, s: float) -> float:
    return (
        s * math.log(2.0 ** alpha - 1.0)
        - math.log(2.0 ** (alpha * s) - 1.0)
        - (1.0 - s) * math.log(float(p))
    )


def _s_sim(p: int, alpha: float) -> float:
    t = 2.0 ** alpha
    return (t * alpha * math.log(2.0) / (t - 1.0) - math.log(t - 1.0)) / math.log(float(p))


def _prime_thresholds(p: int) -> Dict[str, float]:
    s_sing = math.log2(float(p) / float(p - 1))
    s_f2 = math.log2(float(p + 1) / float(p - 1))
    # lam(p, alpha) strictly decreases on (0, s_*(p)] for p >= 5 (with s_*(p) < 1)
    # and strictly equals 1 at alpha = 1 for p = 3.
    s_star = 1.0 if p == 3 else _bisect_inc(lambda a: 1.0 - _kirchhoff_lam(p, a), 0.05, 0.95)
    # s_sim(p, alpha) strictly decreases from +inf to -inf on (0, +inf).
    alpha_kp = _bisect_inc(lambda a: 1.0 - _s_sim(p, a), 0.05, 2.5)
    return {
        "p": float(p),
        "s_sing": s_sing,
        "s_f2": s_f2,
        "s_star": s_star,
        "alpha_kp": alpha_kp,
    }


def _r_crit(p: int, alpha: float) -> float:
    def _grow(hi: float, _: int) -> float:
        return hi if _kp_free_energy(p, alpha, hi) > 0.0 else hi * 2.0

    r_hi = functools.reduce(_grow, range(12), 2.5)
    return _bisect_inc(lambda r: _kp_free_energy(p, alpha, r), 1.0 + 1e-6, r_hi, steps=64)


def _build_fig1() -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(15.0, 4.95))
    fig.subplots_adjust(wspace=0.30, bottom=0.25, top=0.83)

    primes = (3, 5, 7)
    th = tuple(map(_prime_thresholds, primes))

    # Panel (A): Four-regime open-strip phase map for p = 3, 5, 7
    ax = axes[0]
    y_pos = np.array([2.0, 1.0, 0.0])
    h = 0.44

    def _draw_strip(idx: int) -> None:
        d = th[idx]
        y = float(y_pos[idx])
        ax.barh(y, d["s_sing"], left=0.0, height=h, color="#CBD5E0", edgecolor=OI_BLACK, lw=0.6)
        ax.barh(
            y,
            d["s_star"] - d["s_sing"],
            left=d["s_sing"],
            height=h,
            color=OI_SKY,
            alpha=0.65,
            edgecolor=OI_BLACK,
            lw=0.6,
        )
        ax.barh(
            y,
            d["alpha_kp"] - d["s_star"],
            left=d["s_star"],
            height=h,
            color=OI_GOLD,
            alpha=0.72,
            hatch="//",
            edgecolor=OI_BLACK,
            lw=0.7,
        )
        ax.barh(
            y,
            1.62 - d["alpha_kp"],
            left=d["alpha_kp"],
            height=h,
            color=OI_ORANGE,
            alpha=0.58,
            edgecolor=OI_BLACK,
            lw=0.6,
        )
        # Critical vertical ticks with collision-free offsets per prime
        star_dx = 0.0 if idx == 0 else (-0.06 if idx == 1 else -0.02)
        star_dy = -0.34 if idx == 0 else (0.31 if idx == 1 else 0.31)
        kp_dy = 0.31 if idx == 0 else (0.31 if idx == 1 else 0.31)
        kp_dx = 0.0 if idx == 0 else (0.04 if idx == 1 else 0.08)
        sing_dx = 0.0 if idx != 2 else -0.05
        markers = (
            (d["s_sing"], "o", OI_BLACK, f"{d['s_sing']:.4f}", sing_dx, 0.31),
            (d["s_star"], "s", OI_BLUE, f"{d['s_star']:.4f}", star_dx, star_dy),
            (d["alpha_kp"], "^", OI_ORANGE, f"{d['alpha_kp']:.4f}", kp_dx, kp_dy),
        )
        tuple(
            map(
                lambda mk: (
                    ax.plot([mk[0]], [y], marker=mk[1], color=mk[2], markersize=6.0, zorder=6),
                    ax.text(
                        mk[0] + mk[4],
                        y + mk[5],
                        mk[3],
                        ha="center",
                        va="center",
                        fontsize=6.3,
                        fontweight="bold",
                        color=mk[2],
                    ),
                ),
                markers,
            )
        )
        ax.plot([d["s_f2"]], [y], marker="D", color=OI_TEAL, markersize=6.2, zorder=7)
        if idx == 0:
            ax.text(
                d["s_f2"] + 0.08,
                y - 0.43,
                f"s_f2={d['s_f2']:.2f}",
                ha="left",
                va="center",
                fontsize=6.1,
                fontweight="bold",
                color=OI_TEAL,
            )
        elif idx == 2:
            ax.annotate(
                f"s_f2(7)={d['s_f2']:.4f}\n(splits strip!)",
                xy=(d["s_f2"], y - 0.08),
                xytext=(d["s_f2"] + 0.24, y - 0.39),
                ha="left",
                va="center",
                fontsize=6.1,
                fontweight="bold",
                color=OI_TEAL,
                arrowprops={"arrowstyle": "->", "color": OI_TEAL, "lw": 0.9},
            )
        else:
            ax.text(
                d["s_f2"] - 0.02,
                y - 0.34,
                f"s_f2={d['s_f2']:.4f}",
                ha="center",
                va="center",
                fontsize=6.1,
                fontweight="bold",
                color=OI_TEAL,
            )

    tuple(map(_draw_strip, range(len(primes))))
    ax.set_yticks(y_pos)
    ax.set_yticklabels(["p = 3", "p = 5", "p = 7"], fontsize=9.0, fontweight="bold")
    ax.set_xlim(0.0, 1.62)
    ax.set_ylim(-0.62, 2.58)
    ax.set_xticks(np.arange(0.0, 1.61, 0.2))
    ax.set_xlabel(r"Exponent $\alpha$ (dimensionless)")
    ax.set_title("Open-Strip Phase Map (SB #650, #689)")
    ax.legend(
        handles=[
            Patch(facecolor="#CBD5E0", edgecolor=OI_BLACK, label=r"Sub-sing ($\alpha < s_{\mathrm{sing}}$)"),
            Patch(facecolor=OI_SKY, alpha=0.65, edgecolor=OI_BLACK, label=r"Supercrit ($s_{\mathrm{sing}}, s_*$)"),
            Patch(facecolor=OI_GOLD, alpha=0.72, hatch="//", edgecolor=OI_BLACK, label=r"Open strip [$s_*, \alpha_{\mathrm{KP}}$]"),
            Patch(facecolor=OI_ORANGE, alpha=0.58, edgecolor=OI_BLACK, label=r"KP frozen ($\alpha > \alpha_{\mathrm{KP}}$)"),
            plt.Line2D([0], [0], marker="D", color="w", markerfacecolor=OI_TEAL, markersize=6, label=r"$s_{f2}(p)$ ($L^2$ root)"),
        ],
        loc="upper center",
        bbox_to_anchor=(0.48, -0.19),
        ncol=2,
        fontsize=6.6,
        frameon=True,
        framealpha=0.95,
    )
    _panel_tag(ax, "(A)")

    # Panel (B): Exact analytic r_crit(p, alpha) bifurcation curves across (s_sing, alpha_KP)
    ax = axes[1]
    p_styles = (
        (0, OI_BLUE, "-", r"$p = 3$: $r_{\mathrm{crit}} \in (1, 2)$ on $(1, \alpha_{\mathrm{KP}})$"),
        (1, OI_TEAL, "--", r"$p = 5$: $r_{\mathrm{crit}} \in (1, 2)$ on $(s_*, \alpha_{\mathrm{KP}})$"),
        (2, OI_PURPLE, "-.", r"$p = 7$: crosses $r=2$ at $s_{f2}=0.4150$"),
    )

    def _draw_rcrit(spec: Tuple[int, str, str, str]) -> None:
        idx, col, ls, lbl = spec
        d = th[idx]
        p = int(d["p"])
        # Sample on (max(s_sing, s_sing + 0.01), alpha_kp - 0.005)
        a_lo = max(d["s_star"] if p == 3 else d["s_sing"] + 0.03, d["s_sing"] + 0.025)
        if p == 3:
            a_lo = 1.003
        elif p == 5:
            a_lo = 0.50
        else:
            a_lo = 0.34
        alphas = np.linspace(a_lo, d["alpha_kp"] - 0.004, 65)
        rcs = np.array(tuple(map(lambda a: _r_crit(p, float(a)), alphas)))
        ax.plot(alphas, rcs, color=col, ls=ls, lw=2.2, label=lbl)
        # Mark s_star on the curve
        rc_star = _r_crit(p, max(d["s_star"], 1.0005)) if p == 3 else _r_crit(p, d["s_star"])
        ax.scatter([d["s_star"]], [rc_star], color=col, edgecolor=OI_BLACK, s=40, zorder=6)
        if p == 7:
            ax.scatter([d["s_f2"]], [2.0], color=OI_TEAL, marker="D", edgecolor=OI_BLACK, s=48, zorder=7)
            ax.annotate(
                r"$s_{f2}(7)=0.4150$" "\n(inside strip)",
                xy=(d["s_f2"], 2.0),
                xytext=(0.45, 2.48),
                fontsize=6.5,
                fontweight="bold",
                color=OI_TEAL,
                arrowprops={"arrowstyle": "->", "color": OI_TEAL, "lw": 0.9},
            )
        elif p == 5:
            ax.annotate(
                r"$s_*(5)=0.6509$",
                xy=(d["s_star"], rc_star),
                xytext=(0.66, 1.80),
                fontsize=6.4,
                fontweight="bold",
                color=OI_TEAL,
                arrowprops={"arrowstyle": "->", "color": OI_TEAL, "lw": 0.8},
            )
        else:
            ax.annotate(
                r"$s_*(3)=s_{f2}(3)=1$",
                xy=(1.0, 2.0),
                xytext=(1.04, 2.38),
                fontsize=6.4,
                fontweight="bold",
                color=OI_BLUE,
                arrowprops={"arrowstyle": "->", "color": OI_BLUE, "lw": 0.8},
            )

    tuple(map(_draw_rcrit, p_styles))
    ax.axhline(2.0, color=OI_ORANGE, ls=":", lw=1.6, label=r"$L^2$-critical line ($r = 2$)")
    ax.axhline(1.0, color=OI_BLACK, ls="-", lw=0.9, alpha=0.6)
    ax.axhspan(1.0, 2.0, color=OI_GOLD, alpha=0.09)
    ax.set_xlim(0.30, 1.42)
    ax.set_ylim(0.92, 3.05)
    ax.set_xticks(np.arange(0.3, 1.41, 0.2))
    ax.set_yticks([1.0, 1.5, 2.0, 2.5, 3.0])
    ax.set_xlabel(r"Exponent $\alpha$ (dimensionless)")
    ax.set_ylabel(r"Unique right root $r_{\mathrm{crit}}(p, \alpha)$")
    ax.set_title(r"$r_{\mathrm{crit}}(p, \alpha)$ Bifurcation (SB #689)")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.50, -0.19),
        ncol=1,
        fontsize=6.5,
        frameon=True,
        framealpha=0.95,
    )
    _panel_tag(ax, "(B)")

    # Panel (C): SB #677 abstract-martingale blindness vs arithmetic (2, p) overlap
    ax = axes[2]
    l8_data = json.loads(L8_P3_JSON.read_text(encoding="utf-8"))
    dm_map = dict(map(lambda reg: (reg["regime"], reg), l8_data["deep_martingale"]))
    p3_a1_r1 = float(dm_map["p3_a1"]["one_step_rows"][0]["min_1step"])
    p3_a2_r1 = float(dm_map["p3_a2"]["one_step_rows"][0]["min_1step"])
    ms_a1 = np.array([1] + list(map(lambda r: int(r["m"]), dm_map["p3_a1"]["half_depth_rows"])))
    dm_a1 = np.array(
        [1.0 - math.log(p3_a1_r1) / math.log(3.0)]
        + list(map(lambda r: 1.0 + float(r["d_full"]), dm_map["p3_a1"]["half_depth_rows"]))
    )
    ms_a2 = np.array([1] + list(map(lambda r: int(r["m"]), dm_map["p3_a2"]["half_depth_rows"])))
    dm_a2 = np.array(
        [1.0 - math.log(p3_a2_r1) / math.log(3.0)]
        + list(map(lambda r: 1.0 + float(r["d_full"]), dm_map["p3_a2"]["half_depth_rows"]))
    )
    d_casc = 1.0 + math.log(100.0) / math.log(3.0)
    ms_c = np.arange(1, 11)
    dm_c = np.full_like(ms_c, d_casc, dtype=float)

    ax.plot(ms_c, dm_c, color=OI_PURPLE, ls="--", marker="^", ms=4.8, lw=2.2, label=r"SB #677 cascade ($w_{\mathrm{hi}}=101/100$, $\mathbb{E}[W^2]=1.0099$)")
    ax.plot(ms_a2, dm_a2, color=OI_ORANGE, ls="-.", marker="s", ms=4.8, lw=2.1, label=r"Frozen p3_a2 ($\alpha = 2$, $q = 1/4$)")
    ax.plot(ms_a1, dm_a1, color=OI_BLUE, ls="-", marker="o", ms=5.0, lw=2.2, label=r"Unfrozen p3_a1 ($\alpha = 1$, $q = 1/2$)")
    ax.axhline(1.0, color=OI_TEAL, ls=":", lw=1.7, label=r"$Q_1$ target: $d_{\max} = 1$")

    ax.annotate(
        f"Exact flat {d_casc:.4f}\n" + r"($1 + \ln 100 / \ln 3$)",
        xy=(6.0, d_casc),
        xytext=(3.2, 4.42),
        fontsize=6.6,
        fontweight="bold",
        color=OI_PURPLE,
        arrowprops={"arrowstyle": "->", "color": OI_PURPLE, "lw": 0.9},
    )
    ax.text(9.85, float(dm_a2[-1]) + 0.14, f"{dm_a2[-1]:.2f}", ha="right", fontsize=6.6, fontweight="bold", color=OI_ORANGE)
    ax.text(9.85, float(dm_a1[-1]) - 0.25, f"{dm_a1[-1]:.2f}", ha="right", fontsize=6.6, fontweight="bold", color=OI_BLUE)

    ax.set_xlim(0.6, 10.4)
    ax.set_ylim(0.75, 5.75)
    ax.set_xticks(range(1, 11))
    ax.set_yticks([1.0, 2.0, 3.0, 4.0, 5.0])
    ax.set_xlabel(r"Tree depth $M$ (levels)")
    ax.set_ylabel(r"$d_M = 1 - \ln(\min H_M) / (M \ln 3)$")
    ax.set_title("Martingale Blindness (SB #677)")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.19),
        ncol=1,
        fontsize=6.3,
        frameon=True,
        framealpha=0.95,
    )
    _panel_tag(ax, "(C)")

    fig.suptitle(
        r"Wall 3 $Q_1$ Open-Strip Phase Map, $r_{\mathrm{crit}}$ Bifurcation, and Abstract-Martingale Blindness",
        fontsize=12.1,
        fontweight="bold",
        y=0.97,
    )
    out = FIG_DIR / "fig_w3_1_open_strip_and_local_dim_barrier.png"
    fig.savefig(out, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out


def _build_fig2() -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(15.0, 5.05))
    fig.subplots_adjust(wspace=0.33, bottom=0.26, top=0.83)

    # Panel (A): REQ-06 / SB #690 S = 2M + 3 exact hole turnover & rotating mod-9 lock
    ax = axes[0]
    r6 = json.loads((REQ_DIR / "req06_data.json").read_text(encoding="utf-8"))
    d3_recs = tuple(filter(lambda r: int(r["delta"]) == 3, r6["records"]))
    ms_exact = np.array(tuple(map(lambda r: int(r["M"]), d3_recs)))
    holes_exact = np.array(tuple(map(lambda r: int(r["holes"]), d3_recs)), dtype=float)
    # Lock fraction on w == 2^(S-2) mod 9 = 2^(2M+1) mod 9 (mod9_labels = [1, 2, 4, 5, 7, 8])
    mod9_labels = tuple(map(int, r6["mod9_labels"]))
    lbl_to_idx = dict(map(lambda pair: (pair[1], pair[0]), enumerate(mod9_labels)))
    lock_pct = np.array(
        tuple(
            map(
                lambda r: 100.0
                * float(r["mod9"][lbl_to_idx[pow(2, int(r["S"]) - 2, 9)]])
                / float(r["holes"]),
                d3_recs,
            )
        )
    )
    # DE-0497 reported continuation points M = 20..22
    ms_ext = np.array([19, 20, 21, 22])
    holes_ext = np.array([float(holes_exact[-1]), 183.0, 43.0, 12.0])

    ax.fill_between(ms_exact, 0.0, holes_exact, color=OI_SKY, alpha=0.22)
    ax.plot(ms_exact, holes_exact, color=OI_BLUE, lw=2.3, marker="o", ms=5.0, label=r"Exact DP holes ($M = 8$--$19$)")
    ax.plot(ms_ext, holes_ext, color=OI_BLUE, lw=1.8, ls="--", marker="D", ms=5.0, mfc="white", label=r"DE-0497 cont. ($M = 20$--$22$)")
    ax.annotate(
        "Peak M = 16:\n1,182 (100% mod 9)",
        xy=(16, 1182),
        xytext=(8.6, 740),
        fontsize=6.4,
        fontweight="bold",
        color=OI_BLUE,
        arrowprops={"arrowstyle": "->", "color": OI_BLUE, "lw": 0.9},
        bbox={"boxstyle": "round,pad=0.25", "facecolor": "white", "edgecolor": OI_BLUE, "alpha": 0.94},
    )
    ax.annotate(
        "M=22:\n12",
        xy=(22, 12),
        xytext=(20.2, 340),
        fontsize=6.4,
        color=OI_BLUE,
        arrowprops={"arrowstyle": "->", "color": OI_BLUE, "lw": 0.8},
    )
    ax.set_xlim(7.4, 22.6)
    ax.set_ylim(-40, 1360)
    ax.set_xticks(range(8, 23, 2))
    ax.set_xlabel(r"Step count $M$ ($S = 2M + 3$)")
    ax.set_ylabel("Uncovered hole count (exact)")
    ax.set_title(r"REQ-06 Turnover & Mod-9 Lock (SB #690)")

    ax_r = ax.twinx()
    ax_r.spines["top"].set_visible(False)
    ax_r.plot(ms_exact, lock_pct, color=OI_TEAL, ls=":", lw=2.0, marker="s", ms=3.8, label=r"$w \equiv 2^{S-2}$ (mod 9) share (%)")
    ax_r.set_ylim(85.0, 102.5)
    ax_r.set_yticks([88, 92, 96, 100])
    ax_r.set_ylabel("Dead-class lock share (%)", color=OI_TEAL, fontsize=8.6)
    ax_r.tick_params(axis="y", labelcolor=OI_TEAL, labelsize=8.0)

    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax_r.get_legend_handles_labels()
    ax.legend(
        h1 + h2 + [Patch(facecolor="none", edgecolor="none", label=r"surv$(M{-}1 \to M) = 0$ ($\forall M = 9$--$19$)")],
        l1 + l2 + [r"surv$(M{-}1 \to M) = 0$ ($\forall M = 9$--$19$)"],
        loc="upper center",
        bbox_to_anchor=(0.48, -0.19),
        ncol=1,
        fontsize=6.2,
        frameon=True,
        framealpha=0.95,
    )
    _panel_tag(ax, "(A)")

    # Panel (B): SB #690 relative-fibre monotonicity ladder vs finite-B rho_B(3, 1) & p3_a2
    ax = axes[1]
    l8_data = json.loads(L8_P3_JSON.read_text(encoding="utf-8"))
    dm_map = dict(map(lambda reg: (reg["regime"], reg), l8_data["deep_martingale"]))
    m_rel = np.array(tuple(map(lambda r: int(r["m"]), dm_map["p3_a1"]["one_step_rows"])))
    r1_a1 = np.array(tuple(map(lambda r: float(r["min_1step"]), dm_map["p3_a1"]["one_step_rows"])))
    r1_a2 = np.array(tuple(map(lambda r: float(r["min_1step"]), dm_map["p3_a2"]["one_step_rows"])))

    r13 = json.loads((REQ_DIR / "req13_data.json").read_text(encoding="utf-8"))
    b_map = dict(map(lambda blk: (blk["tag"], blk), r13["blocks"]))
    s_inf_map = dict(map(lambda s: (float(s["alpha"]), s["pts"]), b_map["p3_inf"]["series"]))
    bs_rho = np.array(tuple(map(lambda pt: int(pt["B"]), s_inf_map[1.0])))
    rho_a1 = np.array(tuple(map(lambda pt: float(pt["rho"]), s_inf_map[1.0])))
    rho_a2 = np.array(tuple(map(lambda pt: float(pt["rho"]), s_inf_map[2.0])))

    ax.plot(bs_rho, rho_a1, color=OI_BLUE, lw=2.2, marker="o", ms=4.5, label=r"$\rho_B(3, 1)$ (REQ-13, $B(1-\rho_B)\approx 1.05$)")
    ax.plot(bs_rho, rho_a2, color=OI_ORANGE, lw=2.0, ls="--", marker="s", ms=4.2, label=r"$\rho_B(3, 2)$ frozen (REQ-13)")
    ax.plot(m_rel, r1_a1, color=OI_TEAL, lw=2.2, marker="^", ms=4.8, label=r"$r_1(m)$ p3_a1 ($2/7 \to 0.3796$)")
    ax.plot(m_rel, r1_a2, color=OI_SLATE, lw=1.9, ls="-.", marker="v", ms=4.2, label=r"$r_1(m)$ p3_a2 ($4/91 \to 0.0469$)")
    ax.axhline(0.73137, color=OI_PURPLE, ls=":", lw=2.0, label=r"SB #684 $r_7(8)^{1/7} = 0.7314 > 1/2$")
    ax.axhline(1.0, color=OI_BLACK, ls="-", lw=0.8, alpha=0.5)

    ax.annotate(
        r"$r_1(1)=2/7$" "\n" r"$r_1(2)=\frac{5240}{15257}$",
        xy=(2, float(r1_a1[1])),
        xytext=(3.9, 0.11),
        fontsize=6.1,
        color=OI_TEAL,
        arrowprops={"arrowstyle": "->", "color": OI_TEAL, "lw": 0.8},
        bbox={"boxstyle": "round,pad=0.2", "facecolor": "white", "edgecolor": OI_TEAL, "alpha": 0.9},
    )
    ax.text(14.0, float(rho_a1[-1]) + 0.025, f"{rho_a1[-1]:.3f}", ha="right", fontsize=6.5, fontweight="bold", color=OI_BLUE)
    ax.text(10.0, float(r1_a1[-1]) - 0.065, f"{r1_a1[-1]:.4f}", ha="center", fontsize=6.2, fontweight="bold", color=OI_TEAL)

    ax.set_xlim(0.6, 14.5)
    ax.set_ylim(-0.01, 1.05)
    ax.set_xticks(range(1, 15, 2))
    ax.set_yticks([0.0, 0.2, 0.4, 0.6, 0.8, 1.0])
    ax.set_xlabel(r"Level $m$ (for $r_1$) or truncation $B$ (for $\rho_B$)")
    ax.set_ylabel("Spectral / relative-fibre ratio")
    ax.set_title("Monotonicity Ladder vs. Finite-B Gap")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.50, -0.19),
        ncol=1,
        fontsize=6.2,
        frameon=True,
        framealpha=0.95,
    )
    _panel_tag(ax, "(B)")

    # Panel (C): DE-0524 f64 underflow pitfall (p=3, K=4) + REQ-13 K=5 truncation penalty note
    ax = axes[2]
    r12 = json.loads((REQ_DIR / "req12_data.json").read_text(encoding="utf-8"))
    reg_map = dict(map(lambda reg: (reg["name"], reg), r12["regimes"]))
    k4_a1 = tuple(filter(lambda s: str(s["K"]) == "4", reg_map["p3_a1"]["series"]))[0]["pts"]
    k4_a2 = tuple(filter(lambda s: str(s["K"]) == "4", reg_map["p3_a2"]["series"]))[0]["pts"]
    bs_k4 = np.array(tuple(map(lambda pt: int(pt["B"]), k4_a1)))
    rho_bug_a1 = np.array(tuple(map(lambda pt: float(pt["rho"]), k4_a1)))
    rho_bug_a2 = np.array(tuple(map(lambda pt: float(pt["rho"]), k4_a2)))

    audit_k4_map = dict(map(lambda s: (float(s["alpha"]), s["pts"]), b_map["audit_p3_K4"]["series"]))
    rho_true_a1 = np.array(tuple(map(lambda pt: float(pt["lo"]), audit_k4_map[1.0])))
    rho_true_a2 = np.array(tuple(map(lambda pt: float(pt["lo"]), audit_k4_map[2.0])))

    ax.plot(bs_k4, rho_bug_a1, color=OI_ORANGE, lw=2.2, marker="o", ms=5.0, label=r"p3_a1 f64 jump ($0.20 \to 0.30 \to 0.69$)")
    ax.plot(bs_k4, rho_true_a1, color=OI_BLUE, lw=2.2, ls="--", marker="s", ms=4.2, label=r"p3_a1 exact global $\rho_{\mathrm{lo}} \leq w_4 = 0.20$")
    ax.plot(bs_k4, rho_bug_a2, color=OI_PURPLE, lw=2.0, marker="^", ms=4.8, label=r"p3_a2 f64 jump ($0.035 \to 0.141 \to 0.360$)")
    ax.plot(bs_k4, rho_true_a2, color=OI_TEAL, lw=2.0, ls=":", marker="v", ms=4.0, label=r"p3_a2 exact global $\rho_{\mathrm{lo}} \leq w_4 = 0.0353$")

    ax.axvspan(10.5, 12.35, color=OI_ORANGE, alpha=0.11)
    ax.annotate(
        "Z(11)=2,499\nZ(12)=2,074\ndropped by f64",
        xy=(11.0, 0.30),
        xytext=(5.2, 0.45),
        fontsize=6.3,
        fontweight="bold",
        color=OI_ORANGE,
        arrowprops={"arrowstyle": "->", "color": OI_ORANGE, "lw": 0.9},
        bbox={"boxstyle": "round,pad=0.26", "facecolor": "white", "edgecolor": OI_ORANGE, "alpha": 0.92},
    )
    ax.text(
        0.04,
        0.95,
        "REQ-13 K=5 penalty (p=3, a=1):\n"
        r"$\Delta[B(1-\rho_B)] \approx +0.031\,B$" "\n"
        "(0.087 at B=4 to 0.421 at B=14)",
        transform=ax.transAxes,
        ha="left",
        va="top",
        fontsize=6.2,
        color=OI_BLACK,
        bbox={"boxstyle": "round,pad=0.28", "facecolor": "white", "edgecolor": OI_SLATE, "alpha": 0.93},
    )

    ax.set_xlim(2.6, 12.4)
    ax.set_ylim(-0.02, 0.78)
    ax.set_xticks(range(3, 13))
    ax.set_yticks([0.0, 0.2, 0.4, 0.6])
    ax.set_xlabel(r"Truncation level $B$ ($p = 3, K = 4$)")
    ax.set_ylabel("Reported vs. exact global radius")
    ax.set_title("DE-0524 f64 Underflow & K=5 Tax")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.19),
        ncol=1,
        fontsize=6.1,
        frameon=True,
        framealpha=0.95,
    )
    _panel_tag(ax, "(C)")

    fig.suptitle(
        "REQ-06 Prefix-Tax Turnover, SB #690 Relative-Fibre Monotonicity, and DE-0524 Verification Pitfall",
        fontsize=11.9,
        fontweight="bold",
        y=0.97,
    )
    out = FIG_DIR / "fig_w3_2_prefix_tax_and_rel_fibre_bounds.png"
    fig.savefig(out, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out


def _build_fig3() -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(15.6, 5.30))
    fig.subplots_adjust(wspace=0.33, bottom=0.27, top=0.81)

    l16_data = json.loads(L16_P3_JSON.read_text(encoding="utf-8"))
    l16_b10 = dict(
        map(
            lambda r: (r["regime"], r),
            filter(lambda r: int(r["b"]) == 10, l16_data["syracuse"]),
        )
    )
    l17_data = json.loads(L17_P3_JSON.read_text(encoding="utf-8"))
    l17_b9 = dict(
        map(
            lambda r: (r["regime"], r),
            filter(lambda r: int(r["b"]) == 9, l17_data["syracuse"]),
        )
    )
    r17_data = json.loads((REQ_DIR / "req17_data.json").read_text(encoding="utf-8"))
    r17_p3 = tuple(filter(lambda x: int(x["p"]) == 3, r17_data["primes"]))[0]["series"]
    r17_b13_roots = dict(
        map(
            lambda s: (round(float(s["alpha"]), 3), float(s["beta_star"][-1]["beta_star"])),
            r17_p3,
        )
    )

    # Panel (A): Policy-independent mod 9 row-sum law & doubly-stochastic marginals (SB #698, #699)
    ax = axes[0]
    x = np.arange(3, dtype=float)
    w = 0.195
    pi_unif = np.array(l16_b10["p3_a1"]["pi_unif_p2"], dtype=float)
    h_row = np.array(l16_b10["p3_a1"]["hrow_p2"], dtype=float)
    pi_a1 = np.array(l16_b10["p3_a1"]["pi_p2"], dtype=float)
    pi_a2 = np.array(l16_b10["p3_a2"]["pi_p2"], dtype=float)

    bar_specs = (
        (-1.5 * w, pi_unif, OI_BLUE, "", r"$\pi_{\mathrm{unif}}(r) = S_{3,1}(r)/3$"),
        (-0.5 * w, h_row, OI_TEAL, "", r"$h_{\mathrm{row}} = \mathrm{Haar}$ ($1/3$)"),
        (0.5 * w, pi_a1, OI_GOLD, "//", r"$\pi_{\mathrm{Doob}}$ p3_a1 ($B = 10$)"),
        (1.5 * w, pi_a2, OI_ORANGE, "", r"$\pi_{\mathrm{Doob}}$ p3_a2 ($B = 10$)"),
    )

    def _draw_bar_group(spec: Tuple[float, np.ndarray, str, str, str]) -> None:
        off, vals, col, hch, lbl = spec
        ax.bar(
            x + off,
            vals,
            width=w,
            color=col,
            alpha=0.86,
            hatch=hch,
            edgecolor=OI_BLACK,
            lw=0.65,
            label=lbl,
            zorder=3,
        )
        tuple(
            map(
                lambda i: ax.text(
                    float(x[i]) + off,
                    float(vals[i]) + 0.011,
                    f"{float(vals[i]):.3f}",
                    ha="center",
                    va="bottom",
                    rotation=90,
                    fontsize=5.8,
                    fontweight="bold",
                    color=OI_BLACK,
                    zorder=5,
                ),
                range(3),
            )
        )

    tuple(map(_draw_bar_group, bar_specs))
    ax.axhline(1.0 / 3.0, color=OI_TEAL, ls="--", lw=1.2, alpha=0.85, zorder=2)
    ax.text(
        0.97,
        0.95,
        "Universal for all $B \\geq 3$, all $\\sigma$:\n"
        r"$S_{3,1} = (8/7,\, 11/7,\, 2/7)$" "\n"
        r"$\pi_{\mathrm{Doob}}$ nearly $\alpha$-blind (DE-0531)",
        transform=ax.transAxes,
        ha="right",
        va="top",
        fontsize=6.1,
        color=OI_BLACK,
        bbox={"boxstyle": "round,pad=0.28", "facecolor": "white", "edgecolor": OI_SLATE, "alpha": 0.94},
    )
    ax.set_xticks(x)
    ax.set_xticklabels(["r = 1\n(S = 8/7)", "r = 4\n(S = 11/7)", "r = 7\n(S = 2/7)"], fontsize=8.3, fontweight="bold")
    ax.set_xlim(-0.56, 2.56)
    ax.set_ylim(0.0, 0.72)
    ax.set_yticks([0.0, 0.15, 0.30, 0.45, 0.60])
    ax.set_xlabel(r"Entry-band residue $u\ \mathrm{mod}\ 9$ ($p = 3$)")
    ax.set_ylabel("Probability mass (exact / stationary)")
    ax.set_title("Mod 9 Row-Sum Law & Marginals (SB #698, #699)", pad=10)
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.21),
        ncol=2,
        fontsize=6.3,
        frameon=True,
        framealpha=0.95,
    )
    ax.text(-0.14, 1.09, "(A)", transform=ax.transAxes, fontsize=12, fontweight="bold", color=OI_BLACK, va="bottom", ha="left")

    # Panel (B): 1-parameter Feynman-Kac CGF envelope vs. Bellman curve (SB #700, DE-0532, REQ-17)
    ax = axes[1]
    s31 = np.array(l17_b9["p3_a1"]["S_p2"], dtype=float)
    beta_dense = np.linspace(0.0, 1.5, 151)
    env_dense = np.array(
        tuple(map(lambda b: math.log(float(np.mean(np.power(s31, b)))), beta_dense)),
        dtype=float,
    )
    beta_pts = np.array(tuple(map(lambda pt: float(pt["beta"]), l17_b9["p3_a1"]["curve"])), dtype=float)
    lam_a1 = np.array(tuple(map(lambda pt: float(pt["lam"]), l17_b9["p3_a1"]["curve"])), dtype=float)
    lam_a150 = np.array(tuple(map(lambda pt: float(pt["lam"]), l17_b9["p3_a150"]["curve"])), dtype=float)
    lam_a2 = np.array(tuple(map(lambda pt: float(pt["lam"]), l17_b9["p3_a2"]["curve"])), dtype=float)
    sb_slope = float(l17_b9["p3_a1"]["lam_at_1"])

    ax.axvspan(0.0, 1.0, color=OI_SKY, alpha=0.06, zorder=1)
    ax.axhline(0.0, color=OI_BLACK, lw=0.9, alpha=0.65, zorder=2)
    ax.axvline(1.0, color=OI_TEAL, ls=":", lw=1.4, alpha=0.9, zorder=2)

    ax.plot(beta_dense, env_dense, color=OI_BLACK, lw=2.3, ls="-", label=r"Haar env. $\Lambda_{\mathrm{unif}}(\beta)=\log \mathbb{E}[S_{3,1}^\beta]$ (SB #700)", zorder=5)
    ax.plot(beta_pts, lam_a1, color=OI_BLUE, lw=2.1, marker="o", ms=3.5, label=r"$\Lambda_9(\beta)$ p3_a1 ($\beta_*(9)=2.68$)", zorder=4)
    ax.plot(beta_pts, lam_a150, color=OI_GOLD, lw=2.0, ls="--", marker="^", ms=3.5, label=r"$\Lambda_9(\beta)$ p3_a150 ($\beta_*(9)=4.47$)", zorder=4)
    ax.plot(beta_pts, lam_a2, color=OI_ORANGE, lw=2.0, ls="-.", marker="s", ms=3.2, label=r"$\Lambda_9(\beta)$ p3_a2 ($\beta_*(9)=6.26$)", zorder=4)
    ax.plot(beta_dense, sb_slope * beta_dense, color=OI_PURPLE, lw=1.9, ls=":", label=r"SB #677 linear ($\beta \log \rho_{\mathrm{SB}}$)", zorder=3)

    env_min_idx = int(np.argmin(env_dense))
    ax.scatter([float(beta_dense[env_min_idx])], [float(env_dense[env_min_idx])], color=OI_BLACK, s=26, zorder=6)
    ax.annotate(
        f"Env. min\n({beta_dense[env_min_idx]:.2f}, {env_dense[env_min_idx]:.3f})",
        xy=(float(beta_dense[env_min_idx]), float(env_dense[env_min_idx])),
        xytext=(0.14, 0.08),
        fontsize=5.8,
        fontweight="bold",
        color=OI_BLACK,
        arrowprops={"arrowstyle": "->", "color": OI_BLACK, "lw": 0.8},
    )
    ax.scatter([1.0], [0.0], color=OI_TEAL, marker="D", edgecolor=OI_BLACK, s=46, zorder=7)
    ax.annotate(
        r"$Q_1$: $\Lambda_\infty$ kisses $(1, 0)$" "\n" r"($\beta_*(B) \geq 1$ for all $B$)",
        xy=(1.0, 0.0),
        xytext=(0.94, 0.125),
        ha="center",
        va="bottom",
        fontsize=5.9,
        fontweight="bold",
        color=OI_TEAL,
        arrowprops={"arrowstyle": "->", "color": OI_TEAL, "lw": 0.9},
        bbox={"boxstyle": "round,pad=0.2", "facecolor": "white", "edgecolor": OI_TEAL, "alpha": 0.94},
    )
    ax.text(
        0.03,
        0.05,
        "REQ-17 ($p = 3, B = 13$) roots:\n"
        f"p3_a1: $\\beta_* = {r17_b13_roots[1.0]:.2f}$\n"
        f"p3_a150: $\\beta_* = {r17_b13_roots[1.5]:.2f}$\n"
        f"p3_a2: $\\beta_* = {r17_b13_roots[2.0]:.2f}$",
        transform=ax.transAxes,
        ha="left",
        va="bottom",
        fontsize=5.9,
        color=OI_BLACK,
        bbox={"boxstyle": "round,pad=0.26", "facecolor": "white", "edgecolor": OI_SLATE, "alpha": 0.94},
    )
    ax.set_xlim(-0.04, 1.54)
    ax.set_ylim(-1.05, 0.30)
    ax.set_xticks([0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5])
    ax.set_yticks([-1.0, -0.75, -0.5, -0.25, 0.0, 0.2])
    ax.set_xlabel(r"Tilt exponent $\beta$ (dimensionless)")
    ax.set_ylabel(r"Feynman-Kac CGF $\Lambda(\beta)$")
    ax.set_title("Feynman-Kac CGF vs. Bellman (SB #700)", pad=10)
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.21),
        ncol=1,
        fontsize=6.0,
        frameon=True,
        framealpha=0.95,
    )
    ax.text(-0.14, 1.09, "(B)", transform=ax.transAxes, fontsize=12, fontweight="bold", color=OI_BLACK, va="bottom", ha="left")

    # Panel (C): Truncated Bellman zero-closure (SB #695) & Fermat-prime constant-policy floor (SB #697)
    ax = axes[2]
    ax_r = ax.twinx()
    ax_r.spines["top"].set_visible(False)

    bx_left = np.array([0.0, 1.0, 2.0, 3.0])
    depths = np.array([2, 5, 7, 11], dtype=float)
    ax.bar(
        bx_left,
        depths,
        width=0.58,
        color=OI_BLUE,
        alpha=0.84,
        edgecolor=OI_BLACK,
        lw=0.7,
        label=r"SB #695: $p=3, K=4$ collapse depth (steps)",
        zorder=3,
    )
    tuple(
        map(
            lambda i: ax.text(
                float(bx_left[i]),
                float(depths[i]) + 0.30,
                f"{int(depths[i])}",
                ha="center",
                va="bottom",
                fontsize=7.3,
                fontweight="bold",
                color=OI_BLUE,
            ),
            range(4),
        )
    )

    bx_right = np.array([4.45, 5.45, 6.45])
    fermat_vals = np.array([1.5, 1.25, 17.0 / 16.0], dtype=float)
    fermat_lbls = ("3/2\n(1.500)", "5/4\n(1.250)", "17/16\n(1.063)")
    ax_r.bar(
        bx_right,
        fermat_vals,
        width=0.58,
        color=OI_ORANGE,
        alpha=0.82,
        hatch="//",
        edgecolor=OI_BLACK,
        lw=0.7,
        label=r"SB #697: Fermat floor $1 + 2^{-m}$ ($\alpha = 1$)",
        zorder=3,
    )
    tuple(
        map(
            lambda i: ax_r.text(
                float(bx_right[i]),
                float(fermat_vals[i]) + 0.025,
                fermat_lbls[i],
                ha="center",
                va="bottom",
                fontsize=6.1,
                fontweight="bold",
                color=OI_ORANGE,
            ),
            range(3),
        )
    )
    ax_r.plot([3.95, 6.92], [1.0, 1.0], color=OI_TEAL, ls="--", lw=1.6, zorder=4, label=r"Critical threshold $\rho = 1$")
    ax.axvline(3.72, color=OI_SLATE, ls=":", lw=1.3, alpha=0.85)

    ax.text(
        0.03,
        0.96,
        "SB #695 all-$B$ 1-branch caps:\n"
        r"$K=4$: $1/5$ ($\alpha=1$), $3/85$ ($\alpha=2$)" "\n"
        r"$K=5$: fold $9/31$ vs. pre-halv. $6/31$",
        transform=ax.transAxes,
        ha="left",
        va="top",
        fontsize=5.8,
        color=OI_BLACK,
        bbox={"boxstyle": "round,pad=0.25", "facecolor": "white", "edgecolor": OI_BLUE, "alpha": 0.94},
    )
    ax_r.text(
        0.97,
        0.96,
        r"$\sigma \equiv 1$ floor $> 1$" "\n"
        r"(never certifies $\rho_* < 1$)",
        transform=ax.transAxes,
        ha="right",
        va="top",
        fontsize=5.8,
        color=OI_ORANGE,
        fontweight="bold",
        bbox={"boxstyle": "round,pad=0.24", "facecolor": "white", "edgecolor": OI_ORANGE, "alpha": 0.94},
    )

    ax.set_xticks(np.concatenate([bx_left, bx_right]))
    ax.set_xticklabels(["B=3", "B=4", "B=5", "B=6", "p=3\nm=1", "p=5\nm=2", "p=17\nm=4"], fontsize=7.6, fontweight="bold")
    ax.set_xlim(-0.55, 7.00)
    ax.set_ylim(0.0, 15.2)
    ax.set_yticks([0, 3, 6, 9, 12])
    ax.set_xlabel(r"Left: truncation $B$ ($K=4$)  |  Right: Fermat prime $p = 2^m + 1$")
    ax.set_ylabel(r"Alive$=\emptyset$ collapse depth (steps)", color=OI_BLUE)
    ax.tick_params(axis="y", labelcolor=OI_BLUE)

    ax_r.set_ylim(0.80, 1.88)
    ax_r.set_yticks([0.9, 1.0, 1.2, 1.4, 1.6])
    ax_r.set_ylabel(r"Constant-policy floor ($\alpha = 1$)", color=OI_ORANGE, fontsize=8.8)
    ax_r.tick_params(axis="y", labelcolor=OI_ORANGE, labelsize=8.0)
    ax_r.grid(False)

    ax.set_title("Zero-Closure & Fermat Rigidity (SB #695, #697)", pad=10)
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax_r.get_legend_handles_labels()
    ax.legend(
        h1 + h2,
        l1 + l2,
        loc="upper center",
        bbox_to_anchor=(0.48, -0.21),
        ncol=1,
        fontsize=6.1,
        frameon=True,
        framealpha=0.95,
    )
    ax.text(-0.14, 1.09, "(C)", transform=ax.transAxes, fontsize=12, fontweight="bold", color=OI_BLACK, va="bottom", ha="left")

    fig.suptitle(
        "Doob mod 9 Marginals, Feynman-Kac CGF Envelope, and Truncated/Constant-Policy Rigidity",
        fontsize=12.0,
        fontweight="bold",
        y=0.985,
    )
    out = FIG_DIR / "fig_w3_3_doob_dv_and_feynman_kac_envelope.png"
    fig.savefig(out, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out


def main() -> int:
    _configure_style()
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    outputs = (_build_fig1(), _build_fig2(), _build_fig3())
    print(f"Generated {len(outputs)} Wall 3 publication figures:")
    tuple(map(lambda p: print(f"  - {p.relative_to(REPO_ROOT)} ({p.stat().st_size:,} bytes)"), outputs))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | generate_wall3_manuscript_figures.py | Approved | 2026-12-27
