"""CVD-safe Okabe-Ito 300 DPI plotting helpers with lazy Matplotlib import.

Top-level imports are strictly pure stdlib so importing ``collatz_core`` never
loads Matplotlib or adds startup latency. Strictly zero loops and zero
comprehensions; Python 3.9.6+ compatible.
"""

from __future__ import annotations

from functools import reduce
import math
from pathlib import Path
from types import MappingProxyType
from typing import Any, Mapping, Optional, Tuple, Union

OI: Mapping[str, str] = MappingProxyType(
    {
        "blue": "#0072B2",
        "orange": "#D55E00",
        "teal": "#009E73",
        "gold": "#E69F00",
        "purple": "#CC79A7",
        "sky": "#56B4E9",
        "slate": "#94A3B8",
        "bg": "#0b1220",
        "panel": "#111b2e",
        "border": "#243451",
        "text": "#e2e8f0",
        "grid": "#1e2d48",
        "light_bg": "#f8fafc",
        "light_panel": "#ffffff",
        "light_border": "#cbd5e1",
        "light_text": "#0f172a",
        "light_grid": "#e2e8f0",
    }
)

DEFAULT_CLOSURE_CAPTION: str = (
    "Closure posture: collatz_conjecture_closed = false | "
    "wall3_q1_closed_ours = false | "
    "wall3_classical_p3_a1_closed_externally = true"
)

_EM_DASH = "\u2014"
_TRIPLE_HYPHEN = "-" * 3


def _load_plt() -> Any:
    """Import Matplotlib lazily with the non-interactive Agg backend."""
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    return plt


def _theme_colours(theme: str) -> Mapping[str, str]:
    if theme == "light":
        return MappingProxyType(
            {
                "bg": OI["light_bg"],
                "panel": OI["light_panel"],
                "border": OI["light_border"],
                "text": OI["light_text"],
                "grid": OI["light_grid"],
                "caption": "#475569",
            }
        )
    if theme == "dark":
        return MappingProxyType(
            {
                "bg": OI["bg"],
                "panel": OI["panel"],
                "border": OI["border"],
                "text": OI["text"],
                "grid": OI["grid"],
                "caption": OI["slate"],
            }
        )
    raise ValueError(f"Unsupported theme: {theme!r} (expected 'dark' or 'light')")


def _style_axis(ax: Any, cols: Mapping[str, str]) -> None:
    ax.set_facecolor(cols["panel"])
    ax.tick_params(colors=cols["text"], labelsize=8.5)
    ax.grid(color=cols["grid"], linewidth=0.7, alpha=0.85)
    tuple(map(lambda sp: sp.set_color(cols["border"]), ax.spines.values()))
    ax.xaxis.label.set_color(cols["text"])
    ax.yaxis.label.set_color(cols["text"])
    ax.title.set_color(cols["text"])


def create_observatory_figure(
    nrows: int = 1,
    ncols: int = 1,
    figsize: Tuple[float, float] = (13.2, 5.2),
    title: str = "",
    theme: str = "dark",
    dpi: int = 300,
    closure_caption: Optional[str] = DEFAULT_CLOSURE_CAPTION,
) -> Tuple[Any, Any]:
    """Create a themed Okabe-Ito 300 DPI Matplotlib figure and styled axes."""
    plt = _load_plt()
    cols = _theme_colours(theme)
    fig, axes = plt.subplots(nrows, ncols, figsize=figsize, dpi=dpi)
    fig.patch.set_facecolor(cols["bg"])
    tuple(map(lambda ax: _style_axis(ax, cols), fig.axes))
    if title:
        fig.suptitle(
            title,
            color=cols["text"],
            fontsize=12.0,
            fontweight="bold",
            y=0.98,
        )
    if closure_caption:
        fig.text(
            0.5,
            0.006,
            closure_caption,
            ha="center",
            va="bottom",
            fontsize=6.8,
            color=cols["caption"],
        )
    return fig, axes


def add_headroom(
    ax: Any, top_frac: float = 0.14, bottom_frac: float = 0.06
) -> Tuple[float, float]:
    """Expand axis y-limits cleanly in linear or log space to avoid peak clipping."""
    lo, hi = ax.get_ylim()
    if ax.get_yscale() == "log" and lo > 0.0 and hi > 0.0:
        llo = math.log10(lo)
        lhi = math.log10(hi)
        span = lhi - llo if lhi > llo else 1.0
        new_lo = math.pow(10.0, llo - bottom_frac * span)
        new_hi = math.pow(10.0, lhi + top_frac * span)
    else:
        span = hi - lo if hi > lo else 1.0
        new_lo = lo - bottom_frac * span
        new_hi = hi + top_frac * span
    ax.set_ylim(new_lo, new_hi)
    return (float(new_lo), float(new_hi))


def place_clean_legend(
    ax: Any,
    theme: str = "dark",
    loc: str = "best",
    fontsize: float = 7.5,
    **kwargs: Any,
) -> Any:
    """Attach a themed legend with readable border and semi-opaque background."""
    cols = _theme_colours(theme)
    opts = {
        "facecolor": cols["bg"],
        "edgecolor": cols["border"],
        "labelcolor": cols["text"],
        "fontsize": fontsize,
        "framealpha": 0.92,
        "loc": loc,
    }
    opts.update(kwargs)
    return ax.legend(**opts)


def _axis_texts(ax: Any) -> Tuple[str, ...]:
    leg = ax.get_legend()
    leg_texts = tuple(map(lambda t: t.get_text(), leg.get_texts())) if leg is not None else ()
    xtick_texts = tuple(map(lambda t: t.get_text(), ax.get_xticklabels()))
    ytick_texts = tuple(map(lambda t: t.get_text(), ax.get_yticklabels()))
    annot_texts = tuple(map(lambda t: t.get_text(), ax.texts))
    return (
        ax.get_title(),
        ax.get_xlabel(),
        ax.get_ylabel(),
    ) + annot_texts + xtick_texts + ytick_texts + leg_texts


def _collect_figure_texts(fig: Any) -> Tuple[str, ...]:
    sup = getattr(fig, "_suptitle", None)
    sup_text = (sup.get_text(),) if sup is not None else ()
    fig_texts = tuple(map(lambda t: t.get_text(), getattr(fig, "texts", ())))
    ax_texts = reduce(lambda a, b: a + b, map(_axis_texts, fig.axes), ())
    return sup_text + fig_texts + ax_texts


def assert_hygiene_and_save(
    fig: Any,
    out_path: Union[str, Path],
    dpi: int = 300,
    close: bool = True,
    theme: Optional[str] = None,
) -> Path:
    """Reject em dashes and prose triple-hyphens across figure texts, then save PNG."""
    all_texts = _collect_figure_texts(fig)
    bad = tuple(
        filter(lambda s: (_EM_DASH in s) or (_TRIPLE_HYPHEN in s), all_texts)
    )
    if bad:
        raise ValueError(
            f"Figure text hygiene check failed (em dash or triple-hyphen found): {bad[0]!r}"
        )
    target = Path(out_path)
    target.parent.mkdir(parents=True, exist_ok=True)
    facecolor = _theme_colours(theme)["bg"] if theme is not None else fig.get_facecolor()
    fig.savefig(target, dpi=dpi, facecolor=facecolor)
    if close:
        plt = _load_plt()
        plt.close(fig)
    return target


__all__ = (
    "DEFAULT_CLOSURE_CAPTION",
    "OI",
    "add_headroom",
    "assert_hygiene_and_save",
    "create_observatory_figure",
    "place_clean_legend",
)
