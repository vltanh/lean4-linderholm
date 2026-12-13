"""Render the exact rational-parameter roof inside its fixed contact cage.

This is a numerical illustration of the hand-proved fixed-cage theorem,
not a geometric certificate or a claim of unrestricted optimality.  It
uses the existing Roof equations and invokes no Lean/build/CI command.
"""

from pathlib import Path
from fractions import Fraction
import argparse

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Polygon
import numpy as np

from continuum_sharp import Roof


COLORS = {
    "core": "#e6e8ec",
    "core_edge": "#737b88",
    "roof": "#2166ac",
    "roof_fill": "#dbeaf6",
    "cage": "#c56816",
    "cage_fill": "#fff0dd",
    "ink": "#202a35",
    "guide": "#d5d9df",
}


def style_axis(ax):
    ax.set_facecolor("white")
    ax.spines[["top", "right"]].set_visible(False)
    for side in ("bottom", "left"):
        ax.spines[side].set_color("#a5acb5")
        ax.spines[side].set_linewidth(0.7)
    ax.tick_params(axis="both", color="#a5acb5", labelcolor="#4b5663",
                   labelsize=8.5, length=3, width=0.7)
    ax.set_xlabel("$x$", fontsize=10, labelpad=3)
    ax.set_ylabel("$y$", fontsize=10, rotation=0, labelpad=8)


def render(output_dir):
    """Save the two-panel figure as an editable SVG and a high-res PNG."""
    b = float(Fraction(273, 250))
    h = float(Fraction(29391, 20000))
    roof = Roof(b, h)
    body = roof.polygon(650)
    upper = body[2:][::-1]  # Left shoulder to right shoulder.
    apex = h + b * roof.ts
    core = np.array([[-1, 0], [1, 0], [b, h], [-b, h]])
    cage = np.array([[-1, 0], [1, 0], [b, h], [0, apex], [-b, h]])

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "mathtext.fontset": "dejavusans",
        "font.size": 10,
        "text.color": COLORS["ink"],
        "axes.labelcolor": COLORS["ink"],
        "svg.fonttype": "none",
        "svg.hashsalt": "linderholm-fixed-cage",
        "savefig.facecolor": "white",
    })

    fig = plt.figure(figsize=(9.2, 4.75), facecolor="white")
    grid = fig.add_gridspec(1, 2, left=0.055, right=0.98, bottom=0.235,
                           top=0.78, width_ratios=[1.02, 1], wspace=0.25)
    full = fig.add_subplot(grid[0, 0])
    detail = fig.add_subplot(grid[0, 1])

    fig.suptitle("The exact roof is optimal inside a fixed cage",
                 x=0.5, y=0.965, fontsize=14, fontweight="medium")
    fig.text(0.5, 0.897,
             r"$P_4\subseteq L\subseteq Q\ \Longrightarrow\ "
             r"R(L)\leq R(K_0)$, with equality only for $L=K_0$",
             ha="center", va="center", fontsize=11)

    # Fill the actual nested bodies.  Their common base and flanks are
    # drawn once, so overlapping boundary colors cannot imply a gap.
    full.add_patch(Polygon(cage, facecolor=COLORS["cage_fill"],
                           edgecolor="none", zorder=1))
    full.add_patch(Polygon(body, facecolor=COLORS["roof_fill"],
                           edgecolor="none", zorder=2))
    full.add_patch(Polygon(core, facecolor=COLORS["core"],
                           edgecolor="none", zorder=3))
    full.plot([-b, -1, 1, b], [h, 0, 0, h], color=COLORS["core_edge"],
              lw=1.5, zorder=4)
    full.plot([-b, b], [h, h], color=COLORS["core_edge"],
              lw=1.1, ls=(0, (3, 2)), zorder=4)
    full.plot(upper[:, 0], upper[:, 1], color=COLORS["roof"],
              lw=2.0, zorder=5)
    full.plot([-b, 0, b], [h, apex, h], color=COLORS["cage"],
              lw=1.6, ls=(0, (5, 3)), zorder=6)
    full.scatter(core[:, 0], core[:, 1], s=18, facecolor=COLORS["ink"],
                 edgecolor="white", linewidth=0.5, zorder=7)
    full.text(0, 0.79, "$P_4$", ha="center", va="center",
              fontsize=19, color="#596575")
    full.text(0, 0.57, "fixed trapezoid", ha="center", va="center",
              fontsize=9, color="#596575")
    full.annotate("$a_-$", (-1, 0), xytext=(-9, -14),
                  textcoords="offset points", fontsize=10, ha="center")
    full.annotate("$a_+$", (1, 0), xytext=(9, -14),
                  textcoords="offset points", fontsize=10, ha="center")
    full.annotate("$s_-$", (-b, h), xytext=(-12, 6),
                  textcoords="offset points", fontsize=10, ha="center")
    full.annotate("$s_+$", (b, h), xytext=(12, 6),
                  textcoords="offset points", fontsize=10, ha="center")
    full.set_xlim(-1.32, 1.32)
    full.set_ylim(-0.16, 1.68)
    full.set_aspect("equal", adjustable="box")
    full.set_xticks([-1, 0, 1])
    full.set_yticks([0, 0.5, 1, 1.5])
    full.set_title("(a) Four anchors and five cage sides", loc="left",
                   fontsize=10, pad=12)
    style_axis(full)

    # The gap is small, so the second panel uses unequal x/y scales.
    x = np.linspace(-0.46, 0.46, 1601)
    y_body = np.interp(x, upper[:, 0], upper[:, 1])
    y_cage = apex - roof.ts * np.abs(x)
    lower = h - 0.004
    detail.fill_between(x, lower, h, color=COLORS["core"], zorder=1)
    detail.fill_between(x, h, y_body, color=COLORS["roof_fill"], zorder=2)
    detail.fill_between(x, y_body, y_cage, color=COLORS["cage_fill"],
                        zorder=3)
    detail.plot(x, np.full_like(x, h), color=COLORS["core_edge"],
                lw=1.1, ls=(0, (3, 2)), zorder=4)
    detail.plot(x, y_body, color=COLORS["roof"], lw=2.0, zorder=5)
    detail.plot(x, y_cage, color=COLORS["cage"], lw=1.6,
                ls=(0, (5, 3)), zorder=6)
    detail.set_xlim(x[0], x[-1])
    detail.set_ylim(lower, apex + 0.005)
    detail.set_xticks([-0.4, -0.2, 0, 0.2, 0.4])
    detail.set_yticks([1.47, 1.49, 1.51, 1.53])
    detail.set_title("(b) Roof detail · vertical scale enlarged", loc="left",
                     fontsize=10, pad=12)
    detail.grid(axis="y", color=COLORS["guide"], linewidth=0.5, alpha=0.6)
    detail.set_axisbelow(True)
    style_axis(detail)

    handles = [
        Line2D([], [], color=COLORS["core_edge"], lw=1.5,
               ls=(0, (3, 2)), label="$P_4$: fixed trapezoid"),
        Line2D([], [], color=COLORS["roof"], lw=2,
               label="$K_0$: exact roof"),
        Line2D([], [], color=COLORS["cage"], lw=1.6,
               ls=(0, (5, 3)), label="$Q$: outer pentagon"),
    ]
    fig.legend(handles=handles, loc="lower center", bbox_to_anchor=(0.52, 0.091),
               ncol=3, frameon=False, fontsize=9, handlelength=3,
               columnspacing=2.2)
    fig.text(0.5, 0.055,
             r"All convex competitors between $P_4$ and $Q$ are covered, "
             r"including asymmetric bodies and changes in $m(L)$.",
             ha="center", va="center", fontsize=8.7, color="#4b5663")
    fig.text(0.5, 0.018,
             r"Numerical rendering of the exact parameters "
             r"$b=273/250$, $h=29391/20000$; $R=m/A$.",
             ha="center", va="center", fontsize=8.2, color="#687382")

    output_dir = Path(output_dir)
    output_dir.mkdir(parents=True, exist_ok=True)
    stem = output_dir / "fixed-cage"
    description = (
        "Illustration of the fixed-cage theorem only: every convex L with "
        "P4 contained in L contained in Q satisfies R(L) <= R(K0), with "
        "equality only for K0. Left: nested trapezoid, exact roof, and "
        "pentagon. Right: roof detail with enlarged vertical scale."
    )
    fig.savefig(stem.with_suffix(".svg"),
                metadata={"Title": "Exact optimality inside a fixed contact cage",
                          "Description": description, "Date": None})
    svg_path = stem.with_suffix(".svg")
    svg_path.write_text("\n".join(line.rstrip() for line in
                                 svg_path.read_text().splitlines()) + "\n")
    fig.savefig(stem.with_suffix(".png"), dpi=240,
                metadata={"Title": "Exact optimality inside a fixed contact cage",
                          "Description": description})
    plt.close(fig)
    return stem


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output-dir", type=Path,
        default=Path(__file__).resolve().parents[2] / "docs/unrestricted/figures",
    )
    args = parser.parse_args()
    saved = render(args.output_dir)
    print(f"Saved {saved}.svg and {saved}.png")
