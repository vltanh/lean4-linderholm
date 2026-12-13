"""Draw the exact continuum construction; floating point is for illustration only."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from continuum_sharp import Roof


def main():
    roof = Roof(273 / 250, 29391 / 20000)
    out = Path(__file__).resolve().parents[2] / "docs/unrestricted/figures"
    out.mkdir(parents=True, exist_ok=True)
    fig, axes = plt.subplots(1, 2, figsize=(11.5, 5), layout="constrained")
    blue, gold, gray = "#156a9c", "#c97916", "#586675"

    ax = axes[0]
    poly = roof.polygon(300)
    ax.fill(poly[:, 0], poly[:, 1], color=blue, alpha=.18, label="Convex body K")
    closed = np.vstack([poly, poly[0]])
    ax.plot(closed[:, 0], closed[:, 1], color=blue, lw=1.8)
    s = roof.y0 + 1
    triangle = np.array([[0, -1], [s, roof.y0], [-s, roof.y0], [0, -1]])
    ax.plot(triangle[:, 0], triangle[:, 1], color=gray, lw=1.6,
            label="Minimum enclosing right triangle")
    q = .12
    ax.plot([q, 0, -q], [-1 + q, -1 + 2*q, -1 + q], color=gray, lw=1)
    ax.set_aspect("equal")
    ax.set_title("Exact continuum construction")
    ax.text(.03, .03, r"$m(K)=2M$" + "\n" + r"$R(K)>2.02648738$",
            transform=ax.transAxes, color=blue, fontsize=12)
    ax.legend(loc="lower right", fontsize=8, frameon=False)
    ax.set_xlabel("x")
    ax.set_ylabel("y")

    ax = axes[1]
    x = np.linspace(0, roof.xc, 240)
    ax.plot(x, [roof.central(v) for v in x], color=blue, lw=2.5, label="Central quartic")
    ax.plot([roof.xc, roof.xj], [roof.yc, roof.yj], color=gray, lw=2.5,
            label="Common tangent segment")
    t = np.linspace(roof.tc, roof.ts, 240)
    p = np.array([roof.parabola(v) for v in t])
    ax.plot(p[:, 0], p[:, 1], color=gold, lw=2.5, label="Outer parabola")
    ax.plot([roof.xs, roof.b], [roof.ys, roof.h], color=gray, lw=2.5,
            linestyle="--", label="Tangent to shoulder")
    for xx, yy, label in [(roof.xc, roof.yc, r"$x_c$"),
                           (roof.xj, roof.yj, r"$x_j$"),
                           (roof.xs, roof.ys, r"$x_s$")]:
        ax.scatter([xx], [yy], s=22, color=gray, zorder=3)
        ax.annotate(label, (xx, yy), xytext=(0, 9), textcoords="offset points",
                    ha="center", fontsize=10)
    ax.set_xlim(0, .42)
    ax.set_ylim(1.507, 1.526)
    ax.set_title("Roof detail: both tangent segments are required")
    ax.set_xlabel("x")
    ax.set_ylabel("y (expanded scale)")
    ax.legend(loc="lower left", fontsize=8, frameon=False)
    for ax in axes:
        ax.spines[["top", "right"]].set_visible(False)
        ax.grid(alpha=.15)
    fig.savefig(out / "continuum-roof.svg")
    fig.savefig(out / "continuum-roof.png", dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
