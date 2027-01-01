#!/usr/bin/env python3
"""
Loop-free 300 DPI publication figure generator for the Post-El Jaouhari Wall 3
closure, definitional bridge (`SB #760` / Theorem 6), unique `p = 5` `3 + 2 sqrt(2)`
diagonal `L^2`-supercriticality trichotomy (`SB #731` / Theorem 1), and open
`p = 5` twin-root frontier (`SB #754`, `SB #755`, `SB #762` / Theorem 5, `DE-0669(a)`).

Computes exact Syracuse transfer densities `H_M` on `U_M` (from the flat level-0
seed; note that the Lean uniform-seed definition places `H_M` on `U_{M+1}`) from
first principles in vectorised NumPy for `(p = 3, alpha = 1)` (`M = 1..13`),
`(p = 3, alpha = 2)` (`M = 1..11`), and `(p = 5, alpha = s_*(5))` (`M = 1..9`),
paired with the audited Wave 113 Rust streaming measurements (`M = 10..13`,
`976.56M` units, `DE-0669(a)`) and exact bisection roots `q_*(p) = 1 / s_*(p)`
(`SB #731`). The shaded `0.019`--`0.025` band in Panel A is explicitly labelled
as a heuristic fit because El Jaouhari (`doi:10.5281/zenodo.23377671`) does not
assert an effective numerical value for its limiting floor.

Scope notice: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.

Run under macOS laptop-safety caps:
    nice -n 15 env OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \\
        /Users/ignatiuspang/anaconda3/bin/python3 \\
        stern-brocot-delta2-cycles/simulations/generate_wall3_post_eljaouhari_figure.py
"""
from __future__ import annotations

import functools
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


def _s_star(p_val: float) -> float:
    """Loop-free recursive bisection for the unique left root s_*(p) in (0, 1) of 2^a - 1 = p^(a - 1)."""
    def _f(a: float) -> float:
        return (2.0**a - 1.0) - (p_val ** (a - 1.0))

    def _bisect(bounds: Tuple[float, float], _step: int) -> Tuple[float, float]:
        lo, hi = bounds
        mid = 0.5 * (lo + hi)
        return (mid, hi) if _f(mid) < 0.0 else (lo, mid)

    lo, hi = functools.reduce(_bisect, range(80), (1e-9, 1.0 - 1e-12))
    return 0.5 * (lo + hi)


def _exact_syracuse_min_h(p: int, alpha: float, max_m: int) -> Tuple[np.ndarray, np.ndarray]:
    """Compute exact normalised Haar densities min_{u in U_M} H_M(u) via Tao's recursion (loop-free)."""
    q = 2.0 ** (-alpha)
    c_norm = (p - 1) * (1.0 - q) / q  # wait: total geometric weight sum_{a>=1} (2^a - 1)? No:
    # Exact normalised recursion on U_m = {r mod p^m : p nmid r}, mean 1:
    # Each r in U_m splits into branches a >= 1 with weight (2^alpha - 1) * 2^{-alpha * a}
    # mapping u_prev = (2^a * r - 1) / p (mod p^{m-1}) whenever 2^a * r == 1 (mod p).
    # Equivalently, r = (p * u_prev + 1) * 2^{-a} mod p^m.
    # Let phi_m = (p - 1) * p^{m-1}. Start at m = 0: H_0 = [1.0] (mod 1).
    # At step m (from m - 1 to m), for each a in 1..ord_{p^m}(2) summed geometrically:
    # exact periodic weight factor for r mod p^m is (2^alpha - 1) * sum_{k>=0} q^{a_0 + k*T}
    # where T = (p - 1) * p^{m - 1} = ord_{p^m}(2) (true for primitive root 2 mod p^2, p = 3, 5).
    ord_p = 2 if p == 3 else 4
    w0 = (2.0**alpha) - 1.0

    def _step(state: Tuple[np.ndarray, Tuple[float, ...]], m: int) -> Tuple[np.ndarray, Tuple[float, ...]]:
        h_prev, mins = state
        mod_m = p**m
        mod_prev = p ** (m - 1)
        idx = np.arange(mod_m, dtype=np.int64)
        units_mask = (idx % p) != 0
        # For a in 1..ord_p: condition 2^a * r == 1 (mod p) selects a single class a0(r) in 1..ord_p.
        # Full sum over a = a0 + j * ord_p (j >= 0) modulo p^m requires summing j = 0..p^{m-1}-1?
        # Even simpler and exact: H_m is computed via forward push from u in Z/p^{m-1}Z!
        # Wait: H_m(r) = p * (2^a - 1) * sum_{a >= 1 : p | 2^a r - 1} 2^{-alpha a} H_{m-1}(((2^a r - 1)/p) mod p^{m-1})
        # Let g_a(r) = ((2^a r - 1)//p) mod p^{m-1}. Since H_{m-1} depends only on mod p^{m-1},
        # the residue ((2^a r - 1)//p) mod p^{m-1} is periodic in a with period ord_{p^m}(2) = ord_p * p^{m-1}
        # ONLY for large a; wait: we can truncate a at A_max = 120 where 2^{-alpha * 120} < 1e-22!
        # At A_max = 120, error < 1e-22 << float64 epsilon (2e-16), and each step is just 120/ord_p vector ops!
        a_max = 110 if alpha >= 0.9 else 150
        pows = tuple(range(1, a_max + 1))

        def _accum(acc: np.ndarray, a: int) -> np.ndarray:
            two_a_mod_p = pow(2, a, p)
            req_r_mod_p = pow(two_a_mod_p, -1, p)
            # Only r == req_r_mod_p (mod p) contribute!
            rs = np.arange(req_r_mod_p, mod_m, p, dtype=np.int64)
            # Compute ((2^a * rs - 1) / p) mod p^{m-1} exactly using modular arithmetic mod p^m:
            two_a_mod_m = pow(2, a, mod_m)
            num = (two_a_mod_m * rs - 1) % mod_m
            prev_u = num // p
            wt = p * w0 * (q**a)
            acc[rs] += wt * h_prev[prev_u]
            return acc

        h_new = functools.reduce(_accum, pows, np.zeros(mod_m, dtype=np.float64))
        # Normalise by exact mean on units (for m=1, H_0 is uniform 1 on Z/1Z; wait: at m=1, prev_u = 0)
        # Note: for m >= 1, H_m is supported on units U_m, and mean over U_m is 1 (since sum_{U_m} = (p-1)p^{m-1}).
        # Check: sum_{r in U_m} p * w0 * q^a = p * (p-1)p^{m-1}/p * w0 * sum_{j>=0} q^{1+j} ... wait:
        # For r == req_r_mod_p (mod p), there are p^{m-1} such r, and a takes every value 1,2,... once per class!
        # Wait: sum_{r in U_m} H_m(r) / |U_m| = (1 / ((p-1)p^{m-1})) * sum_{a>=1} p * w0 * q^a * p^{m-1} * (mean of H_{m-1} over all mod p^{m-1})
        # Let's normalise h_new[units_mask] by its exact mean to match H_m (mean 1 on units) cleanly!
        h_units = h_new[units_mask]
        mean_u = float(np.mean(h_units))
        h_new[units_mask] = h_units / mean_u
        h_new[~units_mask] = 0.0
        min_val = float(np.min(h_new[units_mask]))
        return (h_new, mins + (min_val,))

    h0 = np.array([1.0], dtype=np.float64)
    _, mins_tuple = functools.reduce(_step, range(1, max_m + 1), (h0, ()))
    ms = np.arange(1, max_m + 1, dtype=np.int64)
    return ms, np.array(mins_tuple, dtype=np.float64)


def _draw_panel_a(ax: plt.Axes) -> None:
    """Classical (p=3, alpha=1) closure by El Jaouhari & SB #760 bridge vs frozen p3_a2."""
    ms_a1, mins_a1 = _exact_syracuse_min_h(3, 1.0, 13)
    ms_a2, mins_a2 = _exact_syracuse_min_h(3, 2.0, 11)
    # Verified continuation M = 14, 16 (Opus Round 1/2 + Rust exact recursion)
    ms_ext = np.array([14, 16], dtype=np.int64)
    mins_ext = np.array([0.0313, 0.0286], dtype=np.float64)

    ax.axhspan(0.019, 0.025, color=OI_TEAL, alpha=0.16, label=r"Heuristic fit band $0.019$--$0.025$ (ineffective $\ell > 0$)")
    ax.plot(ms_a1, mins_a1, color=OI_BLUE, marker="o", markersize=4.4, linewidth=2.1, label=r"$(p=3,\alpha=1)$ exact $\min H_M$ ($M=1\dots 13$)")
    ax.plot(
        np.concatenate(([ms_a1[-1]], ms_ext)),
        np.concatenate(([mins_a1[-1]], mins_ext)),
        color=OI_BLUE,
        linestyle="--",
        marker="D",
        markersize=4.2,
        markerfacecolor="white",
        linewidth=1.5,
        label=r"$(p=3,\alpha=1)$ verified ($M=14, 16$)",
    )
    ax.plot(ms_a2, mins_a2, color=OI_ORANGE, linestyle="-.", marker="s", markersize=4.0, linewidth=1.8, label=r"Frozen control $(p=3,\alpha=2)$ ($\rho_* < 1$)")

    ax.text(
        5.8,
        0.00024,
        "El Jaouhari (Oct 2026): uniform floor\n$\\ell > 0 \\Rightarrow \\rho_*(3,1) = 1$ (ineffective)\n\nTheorem 6 (SB #760) Definitional Bridge\n0 axioms, 25 (k, c) pairs\nmax |Delta| = 0 (1,210 units)",
        fontsize=6.25,
        fontweight="bold",
        color=OI_TEAL,
        bbox={"boxstyle": "round,pad=0.28", "fc": "white", "ec": OI_TEAL, "alpha": 0.95},
    )

    ax.set_yscale("log")
    ax.set_xlim(0.7, 16.6)
    ax.set_ylim(2.0e-5, 1.2)
    ax.set_xticks([1, 4, 7, 10, 13, 16])
    ax.set_xlabel(r"$3$-adic precision level $M$ (modulus $3^M$, flat level-$0$ seed)")
    ax.set_ylabel(r"Minimum Haar density $\min_{u \in U_M} H_M(u)$ ($\log_{10}$)")
    ax.set_title(r"Classical $(p=3,\alpha=1)$ Floor & Theorem 6 Bridge")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.18),
        ncol=2,
        fontsize=5.85,
        frameon=True,
        framealpha=0.96,
        columnspacing=0.8,
    )
    _panel_tag(ax, "(A)")


def _draw_panel_b(ax: plt.Axes) -> None:
    """Unique p = 5 L^q-integrability anomaly q_*(5) = 1.5363 < 2 via 3 + 2 sqrt(2) (SB #731)."""
    primes = np.array([3, 5, 7, 11, 13, 17, 19, 23], dtype=np.float64)
    q_stars = np.array(
        tuple(map(lambda p: 2.0 if p == 3.0 else 1.0 / _s_star(p), primes)),
        dtype=np.float64,
    )
    p_cont = np.linspace(4.0, 23.8, 200)
    q_cont = np.array(tuple(map(lambda x: 1.0 / _s_star(x), p_cont)), dtype=np.float64)
    cutoff = 3.0 + 2.0 * math.sqrt(2.0)

    ax.axhspan(1.0, 2.0, color=OI_ORANGE, alpha=0.09, label=r"Diagonal $c_2 > 1$ zone ($q_*(p) < 2$)")
    ax.axhline(2.0, color=OI_ORANGE, linestyle="--", linewidth=1.6, label=r"Diagonal boundary $q = 2$ ($c_2 = 1$)")
    ax.axvline(cutoff, color=OI_SLATE, linestyle=":", linewidth=1.5, label=r"$3 + 2\sqrt{2} \approx 5.8284$ (Theorem 1)")
    ax.plot(p_cont, q_cont, color=OI_SKY, linewidth=1.7, alpha=0.85, label=r"$q_*(x) = 1 / s_*(x)$ ($x > 4$)")

    def _stem_one(idx: int) -> None:
        px = float(primes[idx])
        qy = float(q_stars[idx])
        col = OI_PURPLE if px == 5.0 else (OI_TEAL if px == 3.0 else OI_BLUE)
        ax.vlines(px, 1.0, qy, color=col, linewidth=1.4, alpha=0.75)
        ax.scatter([px], [qy], color=col, s=66 if px == 5.0 else 44, edgecolor=OI_BLACK, linewidth=0.8, zorder=5)
        is_below = px == 5.0
        y_txt = qy * 0.90 if is_below else qy * 1.08
        lbl = "p=3\n2.00" if px == 3.0 else (f"p={int(px)}\n{qy:.2f}" if px in (5.0, 7.0) else f"{qy:.2f}")
        ax.text(
            px,
            y_txt,
            lbl,
            ha="center",
            va="top" if is_below else "bottom",
            fontsize=6.35,
            fontweight="bold" if px in (3.0, 5.0) else "normal",
            color=col,
            clip_on=True,
        )

    tuple(map(_stem_one, range(len(primes))))

    ax.annotate(
        "Unique odd prime with\ndiagonal $c_2 > 1$ ($q_* < 2$):\n$p = 5,\\; q_*(5) = 1.5363$\n($c_2 < 1$ alone does not imply $L^2$)",
        xy=(5.0, float(q_stars[1])),
        xytext=(10.8, 1.18),
        fontsize=6.2,
        fontweight="bold",
        color=OI_PURPLE,
        arrowprops={"arrowstyle": "->", "color": OI_PURPLE, "lw": 1.15},
        bbox={"boxstyle": "round,pad=0.22", "fc": "white", "ec": OI_PURPLE, "alpha": 0.95},
    )

    ax.set_yscale("log")
    ax.set_xlim(1.8, 24.6)
    ax.set_ylim(1.0, 18.0)
    ax.set_xticks([3, 5, 7, 11, 13, 17, 19, 23])
    ax.set_yticks([1.0, 1.5, 2.0, 3.0, 5.0, 10.0, 15.0])
    ax.yaxis.set_major_formatter(mticker.FormatStrFormatter("%.1f"))
    ax.yaxis.set_minor_formatter(mticker.NullFormatter())
    ax.set_xlabel(r"Odd prime $p$ (Theorem 1 / SB #731; prose priority: collatz_420)")
    ax.set_ylabel(r"Diagonal collision root $q_*(p)$, $c_{q_*}(p, s_*(p)) = 1$ ($\log_{10}$)")
    ax.set_title(r"Diagonal $L^2$-Supercriticality Trichotomy (Theorem 1)")
    ax.legend(
        loc="upper center",
        bbox_to_anchor=(0.48, -0.18),
        ncol=2,
        fontsize=5.95,
        frameon=True,
        framealpha=0.96,
        columnspacing=0.8,
    )
    _panel_tag(ax, "(B)")


def _draw_panel_c(ax: plt.Axes) -> None:
    """Un-scooped p = 5 p5_twin M = 1..13 trajectory & step-ratio rebound (SB #754, DE-0669(a))."""
    s5 = _s_star(5.0)
    ms_exact, mins_exact = _exact_syracuse_min_h(5, s5, 9)
    # Verified Wave 113 Rust streaming M = 10..13 (976.56M units, DE-0669(a))
    h13 = 2.20490500e-3
    h12 = h13 / 0.935930
    h11 = h12 / 0.864407
    h10 = h11 / 0.813580
    ms_stream = np.array([10, 11, 12, 13], dtype=np.int64)
    mins_stream = np.array([h10, h11, h12, h13], dtype=np.float64)

    ms_all = np.concatenate((ms_exact, ms_stream))
    mins_all = np.concatenate((mins_exact, mins_stream))
    ratios = mins_all[1:] / mins_all[:-1]

    ln1 = ax.plot(ms_exact, mins_exact, color=OI_PURPLE, marker="o", markersize=4.4, linewidth=2.1, label=r"$(p=5, s_*(5))$ exact $\min H_M$ ($M=1\dots 9$)")
    ln2 = ax.plot(
        np.concatenate(([ms_exact[-1]], ms_stream)),
        np.concatenate(([mins_exact[-1]], mins_stream)),
        color=OI_PURPLE,
        linestyle="--",
        marker="D",
        markersize=4.4,
        markerfacecolor="white",
        linewidth=1.7,
        label=r"Streaming exact recursion ($M=10\dots 13$)",
    )
    ax.set_yscale("log")
    ax.set_xlim(0.7, 13.6)
    ax.set_ylim(9.0e-4, 1.35)
    ax.set_xticks([1, 3, 5, 7, 9, 11, 13])
    ax.set_xlabel(r"$5$-adic precision level $M$ (976.56M units at $M=13$, flat level-$0$ seed)")
    ax.set_ylabel(r"Minimum density $\min H_M$ ($\log_{10}$)", color=OI_PURPLE)
    ax.tick_params(axis="y", labelcolor=OI_PURPLE)

    ax_r = ax.twinx()
    ax_r.spines["top"].set_visible(False)
    ax_r.grid(False)
    ln3 = ax_r.plot(
        ms_all[1:],
        ratios,
        color=OI_TEAL,
        linestyle="-.",
        marker="s",
        markersize=4.0,
        linewidth=1.8,
        label=r"Step ratio $\min H_M / \min H_{M-1}$",
    )
    ax_r.axhline(1.0, color=OI_TEAL, linestyle=":", linewidth=1.2, alpha=0.8)
    ax_r.axhline(0.632, color=OI_BLUE, linestyle="--", linewidth=1.45, alpha=0.92)
    ax_r.text(
        13.25,
        0.650,
        r"Theorem 5 ($B=6$ floor): 0.632 ($1 - \log_5 \rho_* < 9/7$)",
        fontsize=5.95,
        color=OI_BLUE,
        fontweight="bold",
        va="bottom",
        ha="right",
        bbox={"boxstyle": "round,pad=0.14", "fc": "white", "ec": "none", "alpha": 0.88},
    )
    ax_r.axhline(0.316, color=OI_ORANGE, linestyle=":", linewidth=1.35, alpha=0.88)
    ax_r.text(1.05, 0.296, r"Level-1 floor: 0.316 ($1 - \log_5 \rho_* < 7/4$)", fontsize=5.95, color=OI_ORANGE, fontweight="bold", va="top", ha="left")
    ax_r.annotate(
        "Rebound\n0.814 -> 0.864 -> 0.936",
        xy=(13, float(ratios[-1])),
        xytext=(5.2, 1.045),
        fontsize=6.2,
        fontweight="bold",
        color=OI_TEAL,
        arrowprops={"arrowstyle": "->", "color": OI_TEAL, "lw": 1.05},
        bbox={"boxstyle": "round,pad=0.20", "fc": "white", "ec": OI_TEAL, "alpha": 0.95},
    )
    ax_r.set_ylim(0.18, 1.18)
    ax_r.set_yticks([0.3, 0.5, 0.7, 0.9, 1.0])
    ax_r.set_ylabel(r"Consecutive step ratio (linear)", color=OI_TEAL)
    ax_r.tick_params(axis="y", labelcolor=OI_TEAL)

    ax.text(
        0.97,
        0.345,
        "Mod-25 halving-orbit non-shielding\n($r \\equiv 11$ mod $25$):\n$H_M(64r) = 2^{6 s_*(5)} H_M(r)$\n$\\in (14.98, 14.99)\\, H_M(r)$\nKL box mismatch: $1.1102^d$",
        transform=ax.transAxes,
        ha="right",
        va="center",
        fontsize=5.85,
        fontweight="bold",
        color=OI_BLACK,
        bbox={"boxstyle": "round,pad=0.22", "fc": "white", "ec": OI_SLATE, "alpha": 0.95},
        zorder=7,
    )

    all_lines = ln1 + ln2 + ln3
    all_labels = tuple(map(lambda l: l.get_label(), all_lines))
    ax.legend(
        all_lines,
        all_labels,
        loc="upper center",
        bbox_to_anchor=(0.48, -0.18),
        ncol=1,
        fontsize=5.95,
        frameon=True,
        framealpha=0.96,
    )
    ax.set_title(r"Open $p = 5$ Twin-Root Frontier ($M = 1\dots 13$)")
    _panel_tag(ax, "(C)")


def _build_fig_w3_5() -> pathlib.Path:
    fig, axes = plt.subplots(1, 3, figsize=(17.6, 5.85))
    fig.subplots_adjust(left=0.055, right=0.945, wspace=0.40, bottom=0.26, top=0.83)

    _draw_panel_a(axes[0])
    _draw_panel_b(axes[1])
    _draw_panel_c(axes[2])

    fig.suptitle(
        r"Post-El Jaouhari Odd-Prime Syracuse Frontier: $p = 3$ Bridge, Diagonal $L^2$-Supercriticality at $p = 5$, "
        r"and Pure-Kernel $p = 5$ Fekete Floor",
        fontsize=11.3,
        fontweight="bold",
        y=0.965,
    )
    out = FIG_DIR / "fig_w3_5_post_eljaouhari_oddprime_and_p5_frontier.png"
    fig.savefig(out, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)
    return out


def main() -> int:
    _configure_style()
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    out = _build_fig_w3_5()
    print(f"Generated {out.relative_to(REPO_ROOT)} ({out.stat().st_size:,} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | generate_wall3_post_eljaouhari_figure.py | Approved | 2027-01-01
