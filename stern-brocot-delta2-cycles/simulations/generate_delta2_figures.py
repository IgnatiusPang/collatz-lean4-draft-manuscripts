"""Generate 300 DPI diagnostic figures for the Delta(w) = 2 Phase-Transition Suite.

Follows publication typography and Matplotlib mathtext standards:
- 300 DPI (`savefig.dpi = 300`, `bbox_inches = 'tight'`)
- Colourblind-safe Okabe-Ito palette
- Strict Matplotlib mathtext compliance (`\\leq`, `\\geq`, raw strings `r"..."`)

Outputs:
1. `./figures/fig1_delta2_phase_diagram.png`
2. `./figures/fig2_same_sa_split_and_multiplier_scaling.png`
"""
import math
import pathlib
from fractions import Fraction
from functools import reduce
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "figure.dpi": 300,
        "savefig.dpi": 300,
        "savefig.bbox": "tight",
    }
)

C_BLUE = "#0072B2"
C_VERMILION = "#D55E00"
C_GREEN = "#009E73"
C_ORANGE = "#E69F00"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_GRAY = "#555555"

U_BLK = (1, 1, 0, 1, 0)
V_BLK = (1, 1, 0)


def fast_ones_drift(w: tuple[int, ...]) -> tuple[int, int]:
    def step(acc: tuple[int, int], b: int) -> tuple[int, int]:
        a, d = acc
        return (a + 1, (3 ** a) + 2 * d) if b else (a, 2 * d)

    return reduce(step, reversed(w), (0, 0))


def christoffel_word(S: int, A: int) -> tuple[int, ...]:
    return tuple(map(lambda k: ((k + 1) * A) // S - (k * A) // S, range(S)))


def swap_first_01_to_10(seq: tuple[int, ...]) -> tuple[int, ...]:
    idx = next(
        filter(lambda i: seq[i] == 0 and seq[i + 1] == 1, range(len(seq) - 1))
    )
    return seq[:idx] + (1, 0) + seq[idx + 2 :]


def build_async(U: tuple[int, ...], V: tuple[int, ...], sel: tuple[int, ...]) -> tuple[int, ...]:
    return reduce(lambda acc, b: acc + (V if b else U), sel, ())


def min_qu_over_d(sel: tuple[int, ...]) -> float:
    w0 = build_async(U_BLK, V_BLK, sel)
    S = len(w0)
    A, _ = fast_ones_drift(w0)
    D = (1 << S) - (3 ** A)

    def rot_ratio(j: int) -> Fraction:
        sj = sel[j:] + sel[:j]
        _, dr = fast_ones_drift(build_async(U_BLK, V_BLK, sj))
        qu, rem = divmod(5 * dr - 23 * D, 48)
        assert rem == 0
        return Fraction(qu, D)

    return float(min(map(rot_ratio, range(len(sel)))))


def make_figure_1(fig_dir: pathlib.Path) -> pathlib.Path:
    """Figure 1: Slope-cone phase map (A) & CF-tower smooth-det floor escalation (B)."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.4, 4.5), gridspec_kw={"width_ratios": [1.26, 1.0]}
    )

    # --- Panel A: Slope A/S vs Subshift Regime ---
    s_min, s_max = 0.598, 0.6348
    inv_log2_3 = 1.0 / math.log2(3.0)  # 0.63092975
    s_27 = 17.0 / 27.0                  # 0.62962963
    s_485 = 306.0 / 485.0               # 0.63092784

    ax1.axvspan(s_27, inv_log2_3, color=C_GREEN, alpha=0.17,
                label=r"CF-tower cone $[17/27,\, 1/\log_2 3)$")
    ax1.axvspan(23.0 / 37.0, s_27, color=C_VERMILION, alpha=0.14,
                label=r"Unrenormalisable gap $[23/37,\, 17/27)$")
    ax1.axvspan(inv_log2_3, s_max, color=C_GRAY, alpha=0.13,
                label=r"Supercritical $3^A > 2^S$ ($D < 0$)")

    ax1.axvline(inv_log2_3, color="black", linestyle="--", linewidth=1.2)
    ax1.axvline(s_27, color=C_VERMILION, linestyle=":", linewidth=1.3)
    ax1.axvline(0.600, color=C_BLUE, linestyle="-.", linewidth=1.1)

    # Track y=3.0: Synchronous {11010, 10110}^N & Coprime +110
    ax1.scatter([0.600], [3.05], color=C_BLUE, s=75, zorder=5, marker="s")
    ax1.plot([0.600, 29.0 / 48.0, 17.0 / 28.0, 11.0 / 18.0, 8.0 / 13.0], [3.05] * 5,
             color=C_BLUE, marker="o", markersize=5.5, linewidth=1.6, zorder=4)
    ax1.text(0.6010, 3.24, r"Sync. $\{11010,10110\}^N$ & $+110$ (All $2^N$ closed)",
             fontsize=8.5, color=C_BLUE, fontweight="bold")

    # Track y=2.05: Asynchronous {c27, c19}^* & {c485, c84}^*
    ax1.plot([s_27, 41.0 / 65.0, 94.0 / 149.0, s_485], [2.05] * 4,
             color=C_GREEN, marker="D", markersize=6.0, linewidth=2.0, zorder=5)
    ax1.annotate(r"$(485,306)$ & $(65,41)$", xy=(41.0 / 65.0, 2.05), xytext=(0.6125, 2.40),
                 fontsize=8.2, color="#005A40",
                 arrowprops={"arrowstyle": "->", "color": C_GREEN, "lw": 0.9})
    ax1.text(0.6008, 1.82,
             r"Async. $\{c_{27},c_{19}\}^*$: floor $\geq 6.67\times 10^6$; $\{c_{485},c_{84}\}^*$: floor $\geq 2^{92}$",
             fontsize=8.1, color="#005A40")

    # Track y=1.15: Asynchronous {11010, 110}^* Evaders
    slope_fam = list(map(lambda k: (49 + 22 * k) / (78 + 35 * k), range(5)))
    ax1.scatter([23.0 / 37.0], [1.18], color=C_ORANGE, s=68, marker="^", zorder=5)
    ax1.plot(slope_fam, [1.18] * len(slope_fam), color=C_VERMILION, marker="^",
             markersize=6, linewidth=1.5, zorder=5)
    ax1.scatter([41.0 / 65.0, 94.0 / 149.0], [0.95, 0.95], color=C_PURPLE, s=65, marker="v", zorder=6)

    ax1.annotate(r"$w_{\mathrm{Evader37}}$ ($23/37$)", xy=(23.0 / 37.0, 1.18), xytext=(0.6065, 1.44),
                 fontsize=8.0, color=C_VERMILION,
                 arrowprops={"arrowstyle": "->", "color": C_VERMILION, "lw": 0.85})
    ax1.annotate(r"$w_{\mathrm{Slope}}(k) < 17/27$", xy=(49.0 / 78.0, 1.18), xytext=(0.6168, 1.48),
                 fontsize=8.0, color=C_VERMILION,
                 arrowprops={"arrowstyle": "->", "color": C_VERMILION, "lw": 0.85})
    ax1.annotate(r"Same-$(S,A)$ ghosts", xy=(41.0 / 65.0, 0.95), xytext=(0.6185, 0.56),
                 fontsize=8.0, color="#6C3483",
                 arrowprops={"arrowstyle": "->", "color": C_PURPLE, "lw": 0.85})

    ax1.set_xlim(s_min, s_max)
    ax1.set_ylim(0.32, 3.62)
    ax1.set_yticks([1.1, 2.05, 3.05])
    ax1.set_yticklabels([r"Async. $\{U_5,V_3\}^*$", r"CF-Tower $\{c_p,c_q\}^*$", r"Sync. $\{B_0,B_1\}^N$"])
    ax1.set_xlabel(r"Odd-step density $A / S$ (critical threshold $1 / \log_2 3 \approx 0.63093$)")
    ax1.set_title(r"(A) $\Delta(w) = 2$ Subshift Phase Diagram & $17/27$ Slope Cone")
    ax1.legend(loc="lower left", framealpha=0.94, fontsize=7.9)
    ax1.grid(True, linestyle=":", alpha=0.4)

    # --- Panel B: CF-Tower {2,3}-Smooth Determinant Floor Escalation ---
    levels = [
        r"Level 1" + "\n" + r"$(11010, 110)$",
        r"Level 2" + "\n" + r"$(c_{27}, c_{19})$",
        r"Level 3" + "\n" + r"$(c_{485}, c_{84})$",
    ]
    log2_det = [math.log2(48), 18 + 17 * math.log2(3), 83 + 306 * math.log2(3)]
    log2_floor = [math.log2(5), math.log2(6666924), 92.0]

    x = np.arange(len(levels))
    width = 0.35
    bars1 = ax2.bar(x - width / 2, log2_det, width, color=C_SKY, edgecolor="black", linewidth=0.7,
                    label=r"$\log_2 |\det(U, V)|$ ($\{2,3\}$-smooth)")
    bars2 = ax2.bar(x + width / 2, log2_floor, width, color=C_GREEN, edgecolor="black", linewidth=0.7,
                    label=r"Certified cycle floor $\log_2 x_{\min}$")

    ax2.axhline(71.0, color=C_VERMILION, linestyle="--", linewidth=1.4,
                label=r"Computational verification limit ($2^{71}$)")

    det_offsets = (10, 32, 12)
    tuple(
        map(
            lambda pair: ax2.text(
                pair[0].get_x() + pair[0].get_width() / 2,
                pair[0].get_height() + pair[1],
                f"{pair[0].get_height():.1f}",
                ha="center", va="bottom", fontsize=8.0, color="#1B4F72", fontweight="bold",
            ),
            zip(bars1, det_offsets),
        )
    )

    floor_labels = (r"$\geq 5$", r"$\geq 6.67\times 10^6$", r"$\geq 2^{92}$")
    floor_offsets = (10, 8, 12)
    tuple(
        map(
            lambda triple: ax2.text(
                triple[0].get_x() + triple[0].get_width() / 2 + (0.08 if "6.67" in triple[1] else 0.0),
                triple[0].get_height() + triple[2],
                triple[1],
                ha="center", va="bottom", fontsize=8.0, fontweight="bold", color="#005A40",
            ),
            zip(bars2, floor_labels, floor_offsets),
        )
    )

    ax2.set_xticks(x)
    ax2.set_xticklabels(levels)
    ax2.set_ylim(0, 650)
    ax2.set_ylabel(r"Bit-height $\log_2(\cdot)$")
    ax2.set_title(r"(B) CF-Tower $\{2,3\}$-Smooth $\det(U,V)$ & Cycle Floors")
    ax2.legend(loc="upper left", framealpha=0.94)
    ax2.grid(True, axis="y", linestyle=":", alpha=0.4)

    out = fig_dir / "fig1_delta2_phase_diagram.png"
    fig.tight_layout()
    fig.savefig(out)
    plt.close(fig)
    return out


def make_figure_2(fig_dir: pathlib.Path) -> pathlib.Path:
    """Figure 2: Same-(S,A) phase split across 3 convergents (A) & Q_U/D scaling (B)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.5))

    # --- Panel A: Same-(S, A) Phase Split at (65, 41), (149, 94), and (485, 306) ---
    c27 = christoffel_word(27, 17)
    c19 = christoffel_word(19, 12)
    cases = (
        (r"$(65, 41)$", 1, 2, swap_first_01_to_10(christoffel_word(17, 10))),
        (r"$(149, 94)$", 2, 5, swap_first_01_to_10(christoffel_word(39, 23))),
        (r"$(485, 306)$", 6, 17, swap_first_01_to_10(christoffel_word(127, 75))),
    )
    labels = list(map(lambda c: c[0], cases))

    def eval_split_case(item: tuple) -> tuple[float, float]:
        _, n0, n1, sel_ev = item
        w_s = c27 * n0 + c19 * n1
        a_s, dr_s = fast_ones_drift(w_s)
        D_s = (1 << len(w_s)) - (3 ** a_s)
        return (dr_s / D_s, min_qu_over_d(sel_ev))

    split_vals = tuple(map(eval_split_case, cases))
    c27_max_ratios = list(map(lambda v: v[0], split_vals))
    u5_qu_ratios = list(map(lambda v: v[1], split_vals))

    x = np.arange(len(labels))
    w = 0.34
    b_c27 = ax1.bar(x - w / 2, c27_max_ratios, w, color=C_GREEN, edgecolor="black", linewidth=0.7,
                    label=r"$\{c_{27},c_{19}\}^*$ sorted $\max(C/D)$ (All excluded)")
    b_u5 = ax1.bar(x + w / 2, u5_qu_ratios, w, color=C_PURPLE, edgecolor="black", linewidth=0.7,
                   label=r"$\{11010,110\}^*$ ghost $\min_j(Q_U/D)$ (Evades)")

    ax1.axhline(6666924, color=C_GREEN, linestyle="--", linewidth=1.4,
                label=r"$\{c_{27},c_{19}\}^*$ smooth-$\det$ floor ($6.67\times 10^6$)")
    ax1.axhline(1.0, color=C_PURPLE, linestyle=":", linewidth=1.3,
                label=r"$\{11010,110\}^*$ sub-modulus cutoff ($Q_U / D \leq 1$)")

    ax1.set_yscale("log")
    ax1.set_ylim(0.4, 8e8)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels)
    ax1.set_xlabel(r"Identical coprime cycle signature $(S, A)$")
    ax1.set_ylabel(r"Normalised cycle ratio / multiplier ($\log_{10}$ scale)")
    ax1.set_title(r"(A) Same-$(S,A)$ Phase Split: $\{c_{27},c_{19}\}^*$ vs. $\{11010,110\}^*$")

    tuple(
        map(
            lambda bar: ax1.text(
                bar.get_x() + bar.get_width() / 2,
                bar.get_height() * 1.28,
                f"{bar.get_height():.0f}" if bar.get_height() < 1e4 else f"{bar.get_height()/1e5:.2f}e5",
                ha="center", va="bottom", fontsize=7.9, color="#005A40", fontweight="bold",
            ),
            b_c27,
        )
    )
    tuple(
        map(
            lambda bar: ax1.text(
                bar.get_x() + bar.get_width() / 2,
                bar.get_height() * 1.28,
                f"{bar.get_height():.1f}" if bar.get_height() < 1e3 else f"{bar.get_height()/1e3:.1f}e3",
                ha="center", va="bottom", fontsize=7.9, color="#6C3483", fontweight="bold",
            ),
            b_u5,
        )
    )

    ax1.legend(loc="upper left", framealpha=0.94, fontsize=7.8)
    ax1.grid(True, which="both", axis="y", linestyle=":", alpha=0.35)

    # --- Panel B: Monotonic Escalation Along Best Lower Selector Convergents ---
    conv_selectors = (
        (r"$w_{\mathrm{Evader37}}$", (0, 1, 0, 1, 1, 0, 0, 1, 1)),
        (r"$w_{\mathrm{HighQ65}}$", swap_first_01_to_10(christoffel_word(17, 10))),
        (r"$w_{\mathrm{HighQ149}}$", swap_first_01_to_10(christoffel_word(39, 23))),
        (r"$(233,147)$", swap_first_01_to_10(christoffel_word(61, 36))),
        (r"$(317,200)$", swap_first_01_to_10(christoffel_word(83, 49))),
        (r"$(401,253)$", swap_first_01_to_10(christoffel_word(105, 62))),
        (r"$(485,306)$", swap_first_01_to_10(christoffel_word(127, 75))),
    )

    def eval_conv_point(item: tuple[str, tuple[int, ...]]) -> tuple[int, float, str]:
        lbl, sel = item
        w0 = build_async(U_BLK, V_BLK, sel)
        S0 = len(w0)
        A0, _ = fast_ones_drift(w0)
        assert (1 << S0) > (3 ** A0)
        return (S0, min_qu_over_d(sel), lbl)

    pts = tuple(map(eval_conv_point, conv_selectors))
    pts_S = list(map(lambda p: p[0], pts))
    pts_qu = list(map(lambda p: p[1], pts))
    pts_lbl = list(map(lambda p: p[2], pts))

    s_slope78 = swap_first_01_to_10(christoffel_word(11, 6)) + christoffel_word(9, 5)
    qu_78 = min_qu_over_d(s_slope78)

    ax2.plot(pts_S, pts_qu, color=C_VERMILION, marker="o", markersize=6.2, linewidth=1.9,
             label=r"1-swap convergents $n_1 / N \nearrow \log(32/27)/\log(4/3)$")
    ax2.scatter([78], [qu_78], color=C_BLUE, marker="*", s=120, zorder=6,
                label=rf"Sub-$17/27$ witness $w_{{\mathrm{{Slope78}}}}$ ($Q_U/D = {qu_78:.2f}$)")
    ax2.axhline(1.0, color=C_GRAY, linestyle="--", linewidth=1.2,
                label=r"Single-interval squeeze bound ($Q_U / D = 1$)")

    annot_cfg = {
        37: (14, 1.5),
        65: (-12, 2.2),
        149: (14, 0.72),
        317: (12, 0.65),
        485: (-115, 0.85),
    }
    tuple(
        map(
            lambda pt: ax2.annotate(
                f"{pt[2]}\n({pt[1]:.1f})" if pt[1] < 1000 else f"{pt[2]}\n({pt[1]:.0f})",
                xy=(pt[0], pt[1]),
                xytext=(pt[0] + annot_cfg[pt[0]][0], pt[1] * annot_cfg[pt[0]][1]),
                fontsize=7.8,
                arrowprops={"arrowstyle": "->", "lw": 0.75, "color": C_GRAY},
            ),
            filter(lambda pt: pt[0] in annot_cfg, pts),
        )
    )

    ax2.set_yscale("log")
    ax2.set_xlim(15, 545)
    ax2.set_ylim(0.5, max(pts_qu) * 4.0)
    ax2.set_xlabel(r"Word length $S = 5 n_0 + 3 n_1$")
    ax2.set_ylabel(r"Minimum rotational multiplier $\min_j (Q_U / D)$")
    ax2.set_title(r"(B) Unbounded Multiplier Escalation in $\{11010,110\}^*$")
    ax2.legend(loc="lower right", framealpha=0.94, fontsize=7.8)
    ax2.grid(True, which="both", linestyle=":", alpha=0.35)

    out = fig_dir / "fig2_same_sa_split_and_multiplier_scaling.png"
    fig.tight_layout()
    fig.savefig(out)
    plt.close(fig)
    return out


def main() -> None:
    fig_dir = pathlib.Path(__file__).resolve().parent / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    f1 = make_figure_1(fig_dir)
    f2 = make_figure_2(fig_dir)
    print(f"GENERATED_FIGURES_OK:\n  {f1}\n  {f2}")


if __name__ == "__main__":
    main()
