"""Reproduce the exact-coordinate illustration accompanying refined-roof.md.

The main panel has equal horizontal/vertical scales. The roof-detail panel
explicitly stretches the vertical scale and subtracts a common reference
height for legibility. The picture is an illustration, not a proof premise.
Requires Matplotlib and NumPy; no Lean or build command is invoked.
"""
from pathlib import Path
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from matplotlib.ticker import FuncFormatter
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'research/unrestricted/refined_roof_64_certificate.json'
OUT = ROOT / 'docs/unrestricted/figures/refined-roof.svg'
# Seamons, Zenodo 24095174, companion polygon32.json: positive-x vertices.
OLD_HALF = [
    (1000000000, 0), (1091968785, 1469472656),
    (349869742, 1513802973), (328918963, 1514981454),
    (305114055, 1516208895), (281551473, 1517313391),
    (258227939, 1518297352), (245278210, 1518782967),
    (216700785, 1519838753), (190189025, 1520708670),
    (161639426, 1521511628), (132748011, 1522188770),
    (103565176, 1522735948), (74147890, 1523149629),
    (44558751, 1523427027), (14864679, 1523566218),
]


def main():
    data = json.loads(DATA.read_text())
    p = np.asarray(data['vertices'], dtype=np.float64) / 10**12
    old_positive = np.asarray(OLD_HALF, dtype=np.float64) / 10**9
    old = np.r_[old_positive, old_positive[::-1] * [-1, 1]]
    top = max(y for x, y in data['vertices']) / 10**12
    triangle = np.array([[0., -1.], [1. + top, top], [-1. - top, top]])
    plt.rcParams.update({
        'font.family': 'DejaVu Sans', 'font.size': 10,
        'axes.titlesize': 12, 'axes.labelsize': 10,
        'svg.fonttype': 'none', 'axes.spines.top': False,
        'axes.spines.right': False, 'axes.edgecolor': '#809099',
        'xtick.color': '#43505a', 'ytick.color': '#43505a',
        'text.color': '#23313a', 'axes.labelcolor': '#43505a',
    })
    fig, (ax, detail) = plt.subplots(1, 2, figsize=(12.4, 5.0),
                                   gridspec_kw={'width_ratios': [1.55, 1]})
    fig.subplots_adjust(left=.06, right=.98, bottom=.22, top=.79, wspace=.25)
    fig.suptitle('A refined roof gives a stronger right-triangle obstruction',
                 x=.06, y=.965, ha='left', fontsize=16, fontweight='bold')
    fig.text(.06, .902, r'$2.0264864 < R(P_{64}) < 2.0264865$', fontsize=13)
    blue, teal, orange = '#31698d', '#0d766e', '#bc6429'
    ax.add_patch(Polygon(triangle, closed=True, facecolor=blue, alpha=.055,
                         edgecolor='none', zorder=1))
    closed_triangle = np.r_[triangle, triangle[:1]]
    ax.plot(closed_triangle[:, 0], closed_triangle[:, 1], color=blue,
            linewidth=1.7, label='Explicit containing right triangle', zorder=2)
    ax.add_patch(Polygon(p, closed=True, facecolor=teal, alpha=.17,
                         edgecolor='none', zorder=3))
    closed = np.r_[p, p[:1]]
    ax.plot(closed[:, 0], closed[:, 1], color=teal, linewidth=1.9,
            label='Refined 64-gon', zorder=4)
    apex = triangle[0]
    u = np.array([1., 1.]) / np.sqrt(2)
    v = np.array([-1., 1.]) / np.sqrt(2)
    marker = np.array([apex + .12*u, apex + .12*(u+v), apex + .12*v])
    ax.plot(marker[:, 0], marker[:, 1], color=blue, linewidth=1.1, zorder=5)
    ax.scatter([-1, 1], [0, 0], s=17, color=teal, zorder=5)
    ax.text(0, .68, r'$P_{64}$', ha='center', color=teal, fontsize=15)
    ax.set_xlim(-2.70, 2.70); ax.set_ylim(-1.18, 1.72)
    ax.set_aspect('equal', adjustable='box')
    ax.set_title('Full body and enclosure · equal axis scales', loc='left', pad=12)
    ax.set_xlabel('x'); ax.set_ylabel('y')
    ax.set_xticks([-2, -1, 0, 1, 2]); ax.set_yticks([-1, 0, 1])
    ax.grid(color='#e6ebee', linewidth=.6, zorder=0)
    ax.legend(loc='lower left', frameon=False, fontsize=8.5,
              bbox_to_anchor=(-.015, -.24))
    # Isolate a central roof corner. A common height is subtracted; plotted
    # differences remain exactly the normalized coordinate differences.
    reference = 1523566218 / 10**9
    new_roof = p[(p[:, 1] > 1.5) & (np.abs(p[:, 0]) < .09)]
    old_roof = old[(old[:, 1] > 1.5) & (np.abs(old[:, 0]) < .09)]
    new_roof = new_roof[np.argsort(new_roof[:, 0])]
    old_roof = old_roof[np.argsort(old_roof[:, 0])]
    detail.plot(old_roof[:, 0], 1e6*(old_roof[:, 1]-reference),
                color=orange, linewidth=1.5, linestyle=(0, (4, 2)),
                marker='o', markersize=4.2, markerfacecolor='white',
                label='Published 32-gon', zorder=2)
    detail.plot(new_roof[:, 0], 1e6*(new_roof[:, 1]-reference),
                color=teal, linewidth=1.6, marker='o', markersize=3.2,
                label='Refined 64-gon', zorder=3)
    detail.set_xlim(0, .040); detail.set_ylim(-115, 8)
    detail.set_title('Central roof corner · vertical scale stretched',
                     loc='left', pad=12, fontsize=10.5)
    detail.set_xlabel('x')
    detail.set_ylabel(r'$(y - 1.523566218)\,\times\,10^6$')
    detail.set_xticks([0, .01, .02, .03, .04])
    detail.xaxis.set_major_formatter(FuncFormatter(lambda x, _: f'{x:.2f}'))
    detail.grid(color='#e6ebee', linewidth=.6, zorder=0)
    detail.legend(loc='lower left', frameon=False, fontsize=8.5,
                  bbox_to_anchor=(-.015, -.24))
    detail.text(.5, 1.015, 'A small corner is removed; the full-orientation bound is retained.',
                transform=detail.transAxes, ha='center', va='bottom', fontsize=8,
                color='#586974')
    fig.text(.06, .065,
             'Exact integer vertices are normalized to base endpoints (−1, 0) and (1, 0). '
             'The roof detail uses a different vertical scale.', fontsize=8.4, color='#586974')
    fig.text(.06, .025,
             'Published comparison: J. W. G. Seamons (2026), Zenodo 24095174. '
             'Illustration only; the rational certificate supplies the proof.',
             fontsize=8.4, color='#586974')
    OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT, bbox_inches='tight', facecolor='white',
                metadata={'Title': 'Refined roof polygon and explicit right enclosure',
                          'Description': 'Exact-coordinate illustration. Main axes equal; roof detail vertically stretched.'})
    # A small raster companion is useful for document renderers without SVG.
    fig.savefig(OUT.with_suffix('.png'), bbox_inches='tight', dpi=155, facecolor='white')
    print(OUT)
    print(OUT.with_suffix('.png'))


if __name__ == '__main__':
    main()
