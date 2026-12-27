#!/usr/bin/env python3
"""
Loop-free 300 DPI publication figure generator for Wave L30 (Wall 3 Q1 guide):
fig_w3_4_cold_sublevel_and_odometer_escape.png

Computes exact 1D vectorised p = 3 Syracuse densities H_M (M = 2..11) for
p3_a1 (alpha = 1.0, unfrozen), p3_a150 (alpha = 1.5, intermediate), and
p3_a2 (alpha = 2.0, frozen), plus exact SB #677 det1 (c = 1/100, w_hi = 299/200)
and iid null controls directly from first principles, producing a 3-panel
CVD-safe Okabe-Ito publication figure:

  (A) Cold-sublevel extinction vs. SB #677 binomial floor (SB #704, DE-0536, REQ-18)
  (B) Non-Wieferich multi-branch AM-GM decorrelation vs. SB #677 cascade (SB #706, DE-0538/DE-0541, REQ-19)
  (C) Full-period Hull-Dobell T_2 odometer cold-run escape & Rayleigh pole-capped barrier (SB #707, DE-0539/DE-0540)

Run under macOS laptop-safety caps:
    OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \\
        nice -n 15 python3 stern-brocot-delta2-cycles/simulations/generate_wall3_odometer_figures.py
"""
from __future__ import annotations

import ast
from fractions import Fraction
import functools
import math
import pathlib
import resource
import sys
import time
from typing import Dict, Optional, Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
FIG_PATH = REPO_ROOT / "stern-brocot-delta2-cycles" / "docs" / "figures" / "fig_w3_4_cold_sublevel_and_odometer_escape.png"

# Okabe-Ito CVD-safe light publication palette (matched to generate_wall3_manuscript_figures.py)
OI_BLUE = "#0072B2"
OI_ORANGE = "#D55E00"
OI_TEAL = "#009E73"
OI_GOLD = "#E69F00"
OI_PURPLE = "#CC79A7"
OI_SKY = "#56B4E9"
OI_SLATE = "#4A5568"
OI_BLACK = "#1A202C"

PRIME = 3
ORD_2 = 2
MAX_M = 11
C_BAD = 0.01
P_BAD = 0.01
LOG_3 = math.log(3.0)
RAYLEIGH_CONST = math.sqrt(math.pi) / 2.0
Q_LEG_GRID: Tuple[float, ...] = tuple(map(lambda i: 0.25 * float(i), range(241)))
M_ALL: Tuple[int, ...] = tuple(range(2, MAX_M + 1))
M_DEC: Tuple[int, ...] = tuple(range(3, MAX_M + 1))
M_SAT: Tuple[int, ...] = tuple(range(3, MAX_M + 1))


def _configure_style() -> None:
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 9.2, "axes.titlesize": 10.2,
        "axes.titleweight": "bold", "axes.labelsize": 9.2, "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2, "legend.fontsize": 6.6, "axes.spines.top": False,
        "axes.spines.right": False, "axes.grid": True, "grid.alpha": 0.25,
        "grid.linestyle": "--", "figure.facecolor": "white",
        "axes.facecolor": "#FAFBFC", "savefig.dpi": 300, "savefig.facecolor": "white",
    })


def _pow_int(base: int, exp: int) -> int:
    return functools.reduce(lambda acc, _i: acc * base, range(exp), 1)


def _check_ast_zero_loop(path: pathlib.Path) -> Tuple[int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    nodes = tuple(ast.walk(tree))
    lt = (ast.For, ast.AsyncFor, ast.While)
    ct = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    return (
        len(tuple(filter(lambda n: isinstance(n, lt), nodes))),
        len(tuple(filter(lambda n: isinstance(n, ct), nodes))),
    )


def _pow_base_cycle_np(base: int, mod: int, length: int) -> np.ndarray:
    base_mod = base % mod

    def _double(arr: np.ndarray, _i: int) -> np.ndarray:
        cur_len = int(arr.shape[0])
        if cur_len >= length:
            return arr
        mult = pow(base_mod, cur_len, mod)
        return np.concatenate((arr, (arr * mult) % mod))[:length]

    n_steps = max(0, (length - 1).bit_length())
    return functools.reduce(_double, range(n_steps), np.array([1], dtype=np.int64))


def _build_t2_orbit(m: int) -> np.ndarray:
    pm = _pow_int(PRIME, m)
    return (_pow_base_cycle_np(4, pm * PRIME, pm) - 1) // PRIME


def _geom_cyclic_scan(arr: np.ndarray, q_mult: float, n_len: int) -> np.ndarray:
    rev_bits = tuple(enumerate(reversed(bin(n_len)[2:])))

    def _step(st, item):
        _idx, bit = item
        cur_sum, cur_q, cur_len, p_sum, p_q, p_len = st
        if bit == "1":
            nxt_sum = p_sum.copy() if cur_len == 0 else (cur_sum + cur_q * np.roll(p_sum, -cur_len))
            nxt_q = p_q if cur_len == 0 else (cur_q * p_q)
            nxt_len = cur_len + p_len
        else:
            nxt_sum, nxt_q, nxt_len = cur_sum, cur_q, cur_len
        return (nxt_sum, nxt_q, nxt_len, p_sum + p_q * np.roll(p_sum, -p_len), p_q * p_q, p_len + p_len)

    tot, _, _, _, _, _ = functools.reduce(
        _step,
        rev_bits,
        (np.zeros_like(arr, dtype=np.float64), 1.0, 0, arr.astype(np.float64, copy=True), q_mult, 1),
    )
    return tot


def _advance_syracuse_h(level: int, h_prev: Optional[np.ndarray], alpha: float) -> np.ndarray:
    q = 2.0 ** (-alpha)
    if level == 1:
        cyc1 = _pow_base_cycle_np(2, PRIME, 2)
        v1 = ((2 * cyc1 - 1) % PRIME == 0).astype(np.float64)
        s1 = _geom_cyclic_scan(v1, q, 2) / (1.0 - q * q)
        h1 = np.zeros(PRIME, dtype=np.float64)
        h1[cyc1] = 2.0 * (1.0 - q) * s1
        return h1
    assert h_prev is not None
    pk = _pow_int(PRIME, level)
    pm = pk // PRIME
    d_cyc = 2 * pm
    cyc = _pow_base_cycle_np(2, pk, d_cyc)
    r2c = (2 * cyc - 1) % pk
    w_arr = np.where((r2c % PRIME) == 0, float(PRIME) * (1.0 - q) * h_prev[(r2c // PRIME) % pm], 0.0)
    out = np.zeros(pk, dtype=np.float64)
    out[cyc] = _geom_cyclic_scan(w_arr, q, d_cyc) / (1.0 - (q ** d_cyc))
    return out


def _advance_sb677_iid(level: int, h_prev: Optional[np.ndarray], rng: np.random.Generator) -> np.ndarray:
    prev = np.array([1.0], dtype=np.float64) if level == 1 else h_prev
    assert prev is not None
    n_prev = int(prev.shape[0])
    w_hi = (1.0 - P_BAD * C_BAD) / (1.0 - P_BAD)
    w = np.where(rng.random((PRIME, n_prev)) < P_BAD, C_BAD, w_hi)
    return (w * prev[None, :]).reshape(PRIME * n_prev)


def _sb677_det1_cold_count(m: int, gamma: float) -> int:
    c = Fraction(1, 100)
    w_hi = (Fraction(3) - c) / 2
    thr = 3.0 ** (-float(m) * (gamma - 1.0))

    def _add_k(acc: int, k: int) -> int:
        val = (c ** k) * (w_hi ** (m - k))
        return acc + (math.comb(m, k) * (2 ** (m - k)) if float(val) <= thr else 0)

    return functools.reduce(_add_k, range(m + 1), 0)


def _sb677_det1_log_ratio(q: int) -> float:
    c = Fraction(1, 100)
    w_hi = (Fraction(3) - c) / 2
    half = q // 2
    eq = (c ** (-q) + 2 * (w_hi ** (-q))) / 3
    eh = (c ** (-half) + 2 * (w_hi ** (-half))) / 3
    return math.log(float(eq / (eh * eh)))


def _log_mean_exp(x: np.ndarray) -> float:
    mx = float(np.max(x))
    return mx + math.log(float(np.mean(np.exp(x - mx))))


def _f_legendre(log_h: np.ndarray, m: int, gamma: float) -> float:
    denom = float(m) * LOG_3

    def _val(q: float) -> float:
        if q == 0.0:
            return 1.0
        return 1.0 + (_log_mean_exp((-q) * log_h) - q * float(m) * (gamma - 1.0) * LOG_3) / denom

    return min(map(_val, Q_LEG_GRID))


def _circular_max_run(bad: np.ndarray) -> int:
    n = int(bad.shape[0])
    good_idx = np.flatnonzero(~bad)
    n_good = int(good_idx.shape[0])
    if n_good == 0:
        return n
    if n_good == n:
        return 0
    if n_good == 1:
        return n - 1
    return max(int(np.max(np.diff(good_idx))) - 1, int(good_idx[0]) + n - int(good_idx[-1]) - 1)


def _top_shell_rayleigh_sat(m: int, h_td: np.ndarray) -> float:
    """Compute S_M / sqrt(phi(3^M) * E_M) on pole-capped tau = 1/M signal."""
    n = int(h_td.shape[0])
    sig = np.minimum(h_td, 1.0 / float(m))
    f_pos_abs = np.abs((np.fft.rfft(sig) / float(n))[1:])
    r_pos = np.arange(1, f_pos_abs.shape[0] + 1, dtype=np.int32)
    mask_top = (r_pos % PRIME) != 0
    s_top = 2.0 * float(np.sum(f_pos_abs[mask_top]))
    e_top = 2.0 * float(np.sum((f_pos_abs[mask_top]) ** 2))
    phi_m = float((PRIME - 1) * _pow_int(PRIME, m - 1))
    if e_top <= 0.0:
        return float("nan")
    return s_top / math.sqrt(phi_m * e_top)


def _compute_syracuse_bundle(name: str, alpha: float) -> Dict[str, object]:
    """Compute Panel (A), (B), and (C) metrics for one p = 3 Syracuse regime in one pass."""
    h1 = _advance_syracuse_h(1, None, alpha)
    q_dec = (2.0, 4.0, 8.0, 16.0)

    def _step(st, m: int):
        h_prev, fm12, fm13, fleg13, n13, lk, j05, j1m, sat, max_err = st
        h_cur = _advance_syracuse_h(m, h_prev, alpha)
        pk = _pow_int(PRIME, m)
        pm1 = pk // PRIME
        u_cur = np.arange(pk, dtype=np.int64)
        u_cur = u_cur[(u_cur % PRIME) != 0]
        hu = h_cur[u_cur]
        err = abs(float(np.mean(hu)) - 1.0)
        lh_cur = np.log(np.maximum(hu, 1e-300))

        # Panel (A): cold sublevels for gamma = 1.20 and 1.30
        denom = float(m) * LOG_3
        nc12 = int(np.sum(hu <= (3.0 ** (-float(m) * 0.20))))
        nc13 = int(np.sum(hu <= (3.0 ** (-float(m) * 0.30))))
        v_fm12 = math.log(nc12) / denom if nc12 > 0 else float("nan")
        v_fm13 = math.log(nc13) / denom if nc13 > 0 else float("nan")
        v_fleg13 = _f_legendre(lh_cur, m, 1.30)

        # Panel (B): exact mod 9-disjoint affine shift A_6(v) = 64v + 21 mod 3^{m-1}
        if m >= 3:
            u_prev = np.arange(pm1, dtype=np.int64)
            u_prev = u_prev[(u_prev % PRIME) != 0]
            v2 = (64 * u_prev + 21) % pm1
            lp1 = np.log(np.maximum(h_prev[u_prev], 1e-300))
            lp2 = np.log(np.maximum(h_prev[v2], 1e-300))
            lk_row = tuple(
                map(lambda q: _log_mean_exp((-0.5 * q) * (lp1 + lp2)) - 2.0 * _log_mean_exp((-0.5 * q) * lp1), q_dec)
            )
            lk_next = lk + (lk_row,)
        else:
            lk_next = lk

        # Panel (C): Hull-Dobell T_2 odometer order + pole-capped top-shell Rayleigh saturation
        orb = _build_t2_orbit(m)
        h_td = h_cur[orb]
        j05_next = j05 + (_circular_max_run(h_td < 0.5),)
        j1m_next = j1m + (_circular_max_run(h_td < (1.0 / float(m))),)
        sat_next = sat + ((_top_shell_rayleigh_sat(m, h_td),) if m >= 3 else ())
        return (
            h_cur, fm12 + (v_fm12,), fm13 + (v_fm13,), fleg13 + (v_fleg13,), n13 + (nc13,),
            lk_next, j05_next, j1m_next, sat_next, max(max_err, err),
        )

    _, fm12, fm13, fleg13, n13, lk, j05, j1m, sat, max_err = functools.reduce(
        _step, range(2, MAX_M + 1), (h1, (), (), (), (), (), (), (), (), 0.0)
    )
    assert max_err < 1e-12, f"{name}: mean err {max_err}"
    return {
        "name": name, "alpha": alpha, "fm_120": np.array(fm12, dtype=float),
        "fm_130": np.array(fm13, dtype=float), "fleg_130": np.array(fleg13, dtype=float),
        "n_130": n13, "jmax_05": np.array(j05, dtype=float), "jmax_1m": np.array(j1m, dtype=float),
        "sat_top": np.array(sat, dtype=float), "max_mean_err": max_err,
        "log_kappa": dict(map(lambda i: (q_dec[i], np.array(tuple(map(lambda r: r[i], lk)), dtype=float)), range(len(q_dec)))),
    }


def _compute_sb677_iid_sat() -> np.ndarray:
    """Compute top-shell Rayleigh saturation for SB #677 iid null control (p = 3, M = 3..11)."""
    rng = np.random.default_rng(20261227 + PRIME * 101 + 1)
    h1 = _advance_sb677_iid(1, None, rng)

    def _step(st, m: int):
        h_prev, sat = st
        h_cur = _advance_sb677_iid(m, h_prev, rng)
        return (h_cur, sat + ((_top_shell_rayleigh_sat(m, h_cur),) if m >= 3 else ()))

    _, sat = functools.reduce(_step, range(2, MAX_M + 1), (h1, ()))
    return np.array(sat, dtype=float)


def _panel_tag(ax: plt.Axes, tag: str) -> None:
    ax.text(-0.14, 1.095, tag, transform=ax.transAxes, fontsize=12.0, fontweight="bold", color=OI_BLACK, va="bottom", ha="left")


def _build_figure() -> Tuple[pathlib.Path, Dict[str, object]]:
    _configure_style()
    a1 = _compute_syracuse_bundle("p3_a1", 1.0)
    a150 = _compute_syracuse_bundle("p3_a150", 1.5)
    a2 = _compute_syracuse_bundle("p3_a2", 2.0)
    iid_sat = _compute_sb677_iid_sat()

    ms_all = np.array(M_ALL, dtype=float)
    ms_dec = np.array(M_DEC, dtype=float)
    ms_sat = np.array(M_SAT, dtype=float)

    # Exact SB #677 det1 Panel (A) binomial counts and Panel (B) exponential cascades
    sb_fm13 = np.array(
        tuple(map(lambda m: math.log(_sb677_det1_cold_count(m, 1.30)) / (float(m) * LOG_3), M_ALL)),
        dtype=float,
    )
    sb_lk2 = (ms_dec - 1.0) * _sb677_det1_log_ratio(2)
    sb_lk4 = (ms_dec - 1.0) * _sb677_det1_log_ratio(4)

    fig, axes = plt.subplots(1, 3, figsize=(15.6, 5.45))
    fig.subplots_adjust(wspace=0.29, bottom=0.26, top=0.81)

    # --- Panel (A): Cold-Sublevel Extinction vs. SB #677 Binomial Floor ---
    ax = axes[0]
    ax.axhline(0.0, color=OI_BLACK, ls="--", lw=1.0, alpha=0.75, zorder=2)
    ax.plot(ms_all, sb_fm13, color=OI_PURPLE, ls=":", lw=2.0, marker="D", ms=4.5, label=r"SB #677 det1 ($\gamma=1.30$, exact binom.)", zorder=4)
    ax.plot(ms_all, a2["fm_130"], color=OI_ORANGE, ls="-", lw=2.0, marker="s", ms=4.3, label=r"p3_a2 frozen ($\gamma=1.30$)", zorder=4)
    ax.plot(ms_all, a150["fm_130"], color=OI_GOLD, ls="-.", lw=1.9, marker="^", ms=4.6, label=r"p3_a150 interm. ($\gamma=1.30$)", zorder=3)
    ax.plot(ms_all, a1["fm_120"], color=OI_TEAL, ls="-", lw=2.0, marker="o", ms=4.2, mfc="white", mew=1.3, label=r"p3_a1 unfrozen ($\gamma=1.20$)", zorder=4)

    valid_13 = np.isfinite(a1["fm_130"])
    ax.plot(ms_all[valid_13], a1["fm_130"][valid_13], color=OI_BLUE, ls="-", lw=2.2, marker="o", ms=4.8, label=r"p3_a1 unfrozen ($\gamma=1.30$)", zorder=5)
    ax.plot(ms_all, a1["fleg_130"], color=OI_BLUE, ls="--", lw=1.7, alpha=0.90, label=r"p3_a1 Legendre env. $f_{\mathrm{Leg}}(M,1.30)$", zorder=3)
    ax.scatter([10.0, 11.0], [0.0, 0.0], color=OI_BLUE, marker="x", s=58, linewidths=2.1, zorder=6, label=r"Exact extinction ($N_M=0$, $M\geq 10$)")

    ax.annotate(
        r"$N_9=17 \to N_{10}=0$" "\n" r"($f_{\mathrm{Leg}}<0$ at $M\geq 10$)",
        xy=(10.0, 0.015), xytext=(5.35, 0.085), fontsize=6.6, fontweight="bold",
        color=OI_BLUE, ha="left", va="bottom",
        arrowprops={"arrowstyle": "->", "color": OI_BLUE, "lw": 1.0, "connectionstyle": "arc3,rad=-0.12"},
        bbox={"boxstyle": "round,pad=0.22", "facecolor": "white", "edgecolor": OI_BLUE, "alpha": 0.94},
    )
    ax.set_xlim(1.75, 11.25)
    ax.set_ylim(-0.14, 1.12)
    ax.set_xticks(np.arange(2, 12, 1))
    ax.set_yticks([0.0, 0.2, 0.4, 0.6, 0.8, 1.0])
    ax.set_xlabel(r"Level $M$ (modulus $3^M$)")
    ax.set_ylabel(r"Cold-sublevel exponent $f_M(\gamma) = \log N_M / (M \log 3)$")
    ax.set_title("Cold-Sublevel Extinction (SB #704)", pad=11)
    ax.legend(loc="upper center", bbox_to_anchor=(0.49, -0.18), ncol=2, frameon=True, framealpha=0.96, columnspacing=0.9)
    _panel_tag(ax, "(A)")

    # --- Panel (B): Non-Wieferich Multi-Branch AM-GM Decorrelation ---
    ax = axes[1]
    ax.axhline(0.0, color=OI_BLACK, ls="--", lw=1.2, alpha=0.80, zorder=2)
    ax.plot(ms_dec, sb_lk4, color=OI_PURPLE, ls=":", lw=2.0, marker="D", ms=4.1, label=r"SB #677 det1 ($q=4$, exact)", zorder=4)
    ax.plot(ms_dec, sb_lk2, color=OI_ORANGE, ls="--", lw=2.0, marker="^", ms=4.4, label=r"SB #677 det1 ($q=2$: $(M-1)\ln\frac{29803}{10201}$)", zorder=4)
    ax.plot(ms_dec, a1["log_kappa"][2.0], color=OI_SKY, ls="-", lw=1.9, marker="o", ms=4.0, label=r"p3_a1 ($q=2$)", zorder=4)
    ax.plot(ms_dec, a1["log_kappa"][4.0], color=OI_BLUE, ls="-", lw=2.1, marker="s", ms=4.0, label=r"p3_a1 ($q=4$)", zorder=4)
    ax.plot(ms_dec, a1["log_kappa"][8.0], color=OI_TEAL, ls="-", lw=2.0, marker="v", ms=4.1, label=r"p3_a1 ($q=8$)", zorder=4)
    ax.plot(ms_dec, a1["log_kappa"][16.0], color=OI_GOLD, ls="-", lw=2.0, marker="P", ms=4.3, label=r"p3_a1 ($q=16$)", zorder=4)
    ax.plot(ms_dec, a2["log_kappa"][4.0], color=OI_BLACK, ls="-.", lw=1.9, marker="s", ms=3.8, mfc="white", mew=1.2, label=r"p3_a2 frozen ($q=4$, $\alpha$-blind)", zorder=5)

    ax.annotate(
        r"Cascade blow-up" "\n" r"($+1.072/M$ at $q=2$)",
        xy=(9.0, float(sb_lk2[6])), xytext=(3.3, 8.2), fontsize=6.6, fontweight="bold",
        color=OI_ORANGE, ha="left", va="center",
        arrowprops={"arrowstyle": "->", "color": OI_ORANGE, "lw": 1.0},
        bbox={"boxstyle": "round,pad=0.22", "facecolor": "white", "edgecolor": OI_ORANGE, "alpha": 0.94},
    )
    ax.text(
        0.50, 0.22, r"All Syracuse $q \in \{2,4,8,16\}$" "\n" r"stay strictly $< 0$ under $A_6(v)=64v+21$",
        transform=ax.transAxes, fontsize=6.2, color=OI_SLATE, ha="center", va="center",
        bbox={"boxstyle": "round,pad=0.24", "facecolor": "white", "edgecolor": OI_SLATE, "alpha": 0.94},
    )
    ax.set_xlim(2.75, 11.25)
    ax.set_ylim(-10.5, 12.6)
    ax.set_xticks(np.arange(3, 12, 1))
    ax.set_yticks([-9, -6, -3, 0, 3, 6, 9, 12])
    ax.set_xlabel(r"Level $M$ (modulus $3^{M-1}$ for shift $A_6$)")
    ax.set_ylabel(r"Log decorrelation factor $\ln \kappa_{M,2}(q)$")
    ax.set_title("Multi-Branch AM-GM Decorrelation (SB #706)", pad=11)
    ax.legend(loc="upper center", bbox_to_anchor=(0.49, -0.18), ncol=2, frameon=True, framealpha=0.96, columnspacing=0.9)
    _panel_tag(ax, "(B)")

    # --- Panel (C): T_2 Odometer Cold-Run Escape & Rayleigh Saturation Inset ---
    ax = axes[2]
    ax.plot(ms_all, a2["jmax_05"], color=OI_ORANGE, ls="-", lw=2.2, marker="s", ms=4.3, label=r"p3_a2 frozen ($\tau = 0.5$: $4 \to 143$)", zorder=5)
    ax.plot(ms_all, a2["jmax_1m"], color=OI_GOLD, ls="--", lw=2.0, marker="^", ms=4.4, label=r"p3_a2 frozen ($\tau = 1/M$: $4 \to 44$)", zorder=4)
    ax.plot(ms_all, a1["jmax_05"], color=OI_BLUE, ls="-", lw=2.2, marker="o", ms=4.4, label=r"p3_a1 unfrozen ($\tau = 0.5$: $2 \to 11$, $\Theta(M)$)", zorder=5)
    ax.plot(ms_all, a1["jmax_1m"], color=OI_TEAL, ls="-.", lw=2.0, marker="o", ms=4.1, mfc="white", mew=1.3, label=r"p3_a1 unfrozen ($\tau = 1/M$: flat $2$)", zorder=4)

    ax.annotate("143", xy=(11.0, float(a2["jmax_05"][-1])), xytext=(10.55, 195.0), fontsize=6.6, fontweight="bold", color=OI_ORANGE, ha="center")
    ax.annotate("44", xy=(11.0, float(a2["jmax_1m"][-1])), xytext=(10.65, 62.0), fontsize=6.6, fontweight="bold", color=OI_GOLD, ha="center")
    ax.annotate("11", xy=(11.0, float(a1["jmax_05"][-1])), xytext=(10.65, 15.8), fontsize=6.6, fontweight="bold", color=OI_BLUE, ha="center")
    ax.annotate("flat 2", xy=(9.0, 2.0), xytext=(8.8, 1.32), fontsize=6.5, fontweight="bold", color=OI_TEAL, ha="center")

    ax.set_yscale("log")
    ax.set_xlim(1.75, 11.35)
    ax.set_ylim(1.12, 460.0)
    ax.set_xticks(np.arange(2, 12, 1))
    ax.set_yticks([2, 5, 10, 20, 50, 100, 200])
    ax.get_yaxis().set_major_formatter(matplotlib.ticker.ScalarFormatter())
    ax.set_xlabel(r"Level $M$ along $T_2(v)=4v+1\ (\mathrm{mod}\ 3^M)$")
    ax.set_ylabel(r"Max consecutive cold run $J_{\max}(M; \tau)$ (log scale)")
    ax.set_title(r"$T_2$ Cold-Run Escape & Rayleigh Barrier (SB #707)", pad=11)
    ax.legend(loc="upper center", bbox_to_anchor=(0.49, -0.18), ncol=1, frameon=True, framealpha=0.96)
    _panel_tag(ax, "(C)")

    # Crisp non-overlapping upper-left inset: top-shell Rayleigh saturation (DE-0540)
    ax_in = ax.inset_axes([0.08, 0.56, 0.45, 0.36])
    ax_in.set_facecolor("white")
    ax_in.axhline(RAYLEIGH_CONST, color=OI_BLACK, ls="--", lw=1.0, alpha=0.85, zorder=2)
    ax_in.plot(ms_sat, a1["sat_top"], color=OI_BLUE, lw=1.4, marker="o", ms=2.6, label="a1")
    ax_in.plot(ms_sat, a150["sat_top"], color=OI_GOLD, lw=1.2, ls="-.", marker="^", ms=2.5, label="a1.5")
    ax_in.plot(ms_sat, a2["sat_top"], color=OI_ORANGE, lw=1.3, marker="s", ms=2.4, label="a2")
    m_iid = np.isfinite(iid_sat)
    ax_in.plot(ms_sat[m_iid], iid_sat[m_iid], color=OI_PURPLE, lw=1.2, ls=":", marker="D", ms=2.3, label="iid")
    ax_in.text(11.0, 0.935, r"$\sqrt{\pi}/2 \approx 0.8862$", fontsize=5.2, fontweight="bold", color=OI_BLACK, ha="right", va="bottom", bbox={"boxstyle": "round,pad=0.14", "facecolor": "white", "edgecolor": "none", "alpha": 0.85})
    ax_in.set_title(r"Top-shell $S_M / \sqrt{\varphi(3^M)E_M}$", fontsize=6.0, fontweight="bold", pad=2.5)
    ax_in.set_xlim(2.75, 11.25)
    ax_in.set_ylim(0.77, 1.03)
    ax_in.set_xticks([3, 5, 7, 9, 11])
    ax_in.set_yticks([0.80, 0.886, 0.95, 1.00])
    ax_in.set_yticklabels(["0.80", "0.89", "0.95", "1.00"], fontsize=5.3)
    ax_in.tick_params(axis="x", labelsize=5.4, pad=1.5)
    ax_in.tick_params(axis="y", labelsize=5.4, pad=1.5)
    ax_in.grid(True, alpha=0.22, linestyle="--")
    ax_in.spines["top"].set_visible(True)
    ax_in.spines["right"].set_visible(True)
    ax_in.legend(loc="lower center", ncol=4, fontsize=4.8, handlelength=1.1, columnspacing=0.5, frameon=False, borderaxespad=0.2)

    fig.suptitle(
        r"Wall 3 $p=3$ Cold-Sublevel Extinction, Multi-Branch Decorrelation, and $T_2$ Odometer Barriers (L23 to L28)",
        fontsize=12.0,
        fontweight="bold",
        y=0.99,
    )
    FIG_PATH.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_PATH, dpi=300, bbox_inches="tight", pad_inches=0.14)
    plt.close(fig)

    summary = {
        "a1_n130": a1["n_130"], "a1_fleg130_m8_11": tuple(map(lambda x: round(float(x), 4), a1["fleg_130"][6:])),
        "a1_lk2_m10": round(float(a1["log_kappa"][2.0][7]), 6), "a1_lk4_m10": round(float(a1["log_kappa"][4.0][7]), 6),
        "a1_lk8_m10": round(float(a1["log_kappa"][8.0][7]), 6), "a1_lk16_m10": round(float(a1["log_kappa"][16.0][7]), 6),
        "a2_lk4_m10": round(float(a2["log_kappa"][4.0][7]), 6), "sb_lk2_m10": round(float(sb_lk2[7]), 6),
        "a1_j05_end": int(a1["jmax_05"][-1]), "a2_j05_end": int(a2["jmax_05"][-1]),
        "a1_j1m_end": int(a1["jmax_1m"][-1]), "a2_j1m_end": int(a2["jmax_1m"][-1]),
        "sat_m11": tuple(map(lambda v: round(float(v), 4), (a1["sat_top"][-1], a150["sat_top"][-1], a2["sat_top"][-1], iid_sat[-1]))),
        "max_mean_err": max(a1["max_mean_err"], a150["max_mean_err"], a2["max_mean_err"]),
    }
    return (FIG_PATH, summary)


def main() -> int:
    t0 = time.perf_counter()
    lc, cc = _check_ast_zero_loop(pathlib.Path(__file__).resolve())
    assert lc == 0 and cc == 0, f"AST check failed: loops={lc}, comps={cc}"
    out_path, summary = _build_figure()
    rss_raw = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_rss_mb = rss_raw / (1024.0 * 1024.0 if sys.platform == "darwin" else 1024.0)
    elapsed = time.perf_counter() - t0
    print(f"Saved: {out_path.relative_to(REPO_ROOT)} ({out_path.stat().st_size:,} bytes)")
    print(f"AST: loops={lc}, comps={cc} | elapsed={elapsed:.3f}s | peak_rss={peak_rss_mb:.2f} MB")
    print(f"Summary: {summary}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | generate_wall3_odometer_figures.py | Approved | 2026-12-27
