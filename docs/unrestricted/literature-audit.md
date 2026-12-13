# Unrestricted Linderholm: literature and source audit

Audit date: 12 December 2026. This record distinguishes retrieved sources,
recomputed mathematics, and open research targets.

## The unrestricted factor-two assertion has a prior counterexample

John W. G. Seamons, *A Pentagonal Counterexample to the Linderholm Conjecture:
Exact certificates for enclosing right triangles*, 10 November 2026,
[version DOI 10.5281/zenodo.24095174](https://doi.org/10.5281/zenodo.24095174),
[concept DOI 10.5281/zenodo.24095173](https://doi.org/10.5281/zenodo.24095173).

The primary Zenodo metadata classifies this as a preprint, licensed CC BY 4.0.
The deposited PDF and verification archive were downloaded and read directly;
their MD5 checksums matched the repository metadata. DataCite independently
confirmed the author, title, date, and DOI. No independent peer review or
proof-assistant verification was located.

For

\[
P=\operatorname{conv}\{(-38,0),(38,0),(41,55),(0,57),(-41,55)\},
\]

the preprint establishes

\[
|P|=4427,\qquad
\min_{T\supseteq P,\ T\text{ right}}|T|
=\frac{15100554}{1685},\qquad
R(P)=\frac{794766}{392605}>2.
\]

Its printed argument uses twelve quadratic interval inequalities, reflection,
and an attaining rational triangle. It also supplies a decagon and a 32-gon
with certified ratios respectively in `(2.02644, 2.026444)` and
`(2.026485, 2.026486)`. It makes no claim of universal extremality. These
constructions and the factor-two disproof must be credited to Seamons; they
are not discoveries of this repository.

## What was independently checked here

The printed pentagon rows were transcribed separately into exact rational
arithmetic. For every row, both affine coordinate bounds are nonnegative at
both endpoints, and the product-minus-target quadratic has a negative leading
coefficient and nonnegative endpoint values. Thus concavity supplies the
entire interval; this is not a numerical angular mesh. The two equality rows
have zero endpoint margin; the other ten have positive margin.

The geometric implication was checked directly: if a point has nonnegative
coordinates `(x,y)` in a right triangle of legs `L,H`, then
`x/L + y/H ≤ 1` implies `2xy ≤ LH/2`. Two contained anchor points give lower
bounds on these coordinates for any placement of the right-angle vertex.
The two charts together with reflection and leg exchange cover all ordered
orthonormal frames. This accounts for arbitrary orientations, leg ratios,
translations, and the entire convex hull.

The author's verifier was inspected before being executed. Its exact-rational
checks passed for all three deposited witnesses. This is a computational
cross-check of credited work, not a Lean proof or independent human review.
No downloaded program is imported into the Lean development.

## Lean translation of the printed certificate

`Linderholm/UnrestrictedPentagonCertificates.lean` is a new, uncompiled module
importing only Mathlib. It gives the five actual coordinate pairs, the twelve
published interval rows, their edge points, affine coordinate functions, and
the exact target `7550277/1685`.

| Declaration | Supplied statement |
| --- | --- |
| `affine_nonneg_on_interval` | Affine endpoint interpolation |
| `concave_quadratic_nonneg_on_interval` | Concave quadratic endpoint interpolation |
| `affine_product_certificate` | Reusable scalar product certificate |
| `all_rows_checked` | Exact rational endpoint, sign, concavity, and edge-parameter checks for all twelve rows |
| `row_sound` | The coordinate and product bounds throughout each interval |
| `normalized_frame` | Unit, orthogonal normalized chart vectors |
| `row_normalized_product` | The target lower bound for the actual normalized coordinate product |
| `positive_chart_covered`, `negative_chart_covered` | Complete coverage of both printed parameter charts |
| `chart_certificate` | A sound witness for every parameter in either chart |

All arithmetic is expressed with `norm_num`, `ring`, and ordinary algebraic
proofs. No proof-hole placeholder, custom axiom, native computation, external
checker, or numerical oracle occurs in the module. The geometry converting
arbitrary containing triangles to these charts, reflection, and actual area
is a separate proof obligation; this certificate module does not silently
claim those bridges. No Lean, Lake, compilation, or CI was run.

## Earlier primary sources

1. Christoph Thäle, [*A note on a problem posed by Linderholm*](https://doi.org/10.1007/s00022-025-00783-4),
   *Journal of Geometry* 117, article 1 (2026), published online 22 November
   2025. The full publisher text was read. It states the general factor-two
   question and proves a constant-width bound of `2.07016…`. Its introduction
   reports Mögling's earlier results for trapezoids and arbitrary quadrilaterals.
   Those original Mögling papers were not independently read in this audit;
   any claim that five is the minimum counterexample vertex count relies on
   that reported quadrilateral theorem.
2. Prosenjit Bose and Jean-Lou De Carufel,
   [*Minimum-Area Enclosing Triangle with a Fixed Angle*](https://arxiv.org/abs/1009.3006),
   *Computational Geometry* 47(1), 90–109 (2014), DOI
   [10.1016/j.comgeo.2013.07.002](https://doi.org/10.1016/j.comgeo.2013.07.002).
   This already gives a linear-time algorithm when the input is a convex
   polygon. A polygon reduction here must not be presented as the first
   general fixed-angle enclosing-triangle algorithm.
3. Ferenc Fodor and Florian Grundbacher,
   [*On the minimal area of quadrangles circumscribed about planar convex bodies*](https://arxiv.org/abs/2506.05185),
   *Discrete Mathematics* 349(7), 115087 (2026), DOI
   [10.1016/j.disc.2026.115087](https://doi.org/10.1016/j.disc.2026.115087).
   Their theorem gives a containing quadrangle with area less than
   `(1 - 2.6 × 10⁻⁷) √2` times the body's area. Combining it with Mögling's
   reported quadrilateral theorem gives the immediate unrestricted upper
   bound `C_right ≤ 2 (1 - 2.6 × 10⁻⁷) √2`. This is a corollary of credited
   results, not a newly established best upper bound or a formalized theorem
   in this repository.

## Research target after this audit

The meaningful unrestricted extremal problem is now to determine or bound

\[
C_{\mathrm{right}}=
\sup_{K\text{ planar convex body}}
\inf_{T\supseteq K,\ T\text{ right}}\frac{|T|}{|K|}.
\]

The credited 32-gon implies `C_right > 2.026485`. Its exact value and global
extremizers are not determined by the sources above. Better witnesses,
universal upper bounds, a solved roof-family optimization, or rigorous
stability results are possible extensions. The constant-width results in
PR #1 do not imply an unrestricted bound: area increases during completion,
so a containing constant-width body does not preserve the required ratio.

Searches were performed with both available web search engines. They were
sufficient to locate and check the counterexample but do not establish
exhaustive priority for later extensions.

## 13 December continuation

The new [diameter and two-cap argument](universal-upper-continuation.md)
proves the unrestricted bound `C_right ≤ 12/5 = 2.4`, independently of the
quadrangle-approximation route above. The
[scalar companion](cap-inequality-audit.md) contains the entire rational
four-region calculation. Combining it with this repository's continuum
witness gives `2.02648738 < C_right ≤ 2.4`.

Additional searches for Linderholm, right-triangle enclosures, `12/5`, and
`2.4` did not locate a primary source with this bound. That negative search
result does not establish priority or exclude a stronger bound under other
terminology. No best-known or novelty claim is made on this basis.

The subsequent [single-cap square-factor proof](sharp-two-cap-bound.md)
improves the upper result to `R(K)<9/4` and, by the proved attainment theorem,
`C_right<9/4`. It also identifies `9/4` as the exact diameter-frame constant.
Searches for Linderholm/right-triangle enclosure together with `9/4` and
`2.25` did not locate a primary source asserting this result. This remains
a limited literature search, not an exhaustive priority or best-known claim.

## Adaptive quadrilateral continuation

The [adaptive-direction proof](adaptive-direction-bound.md) now gives
`C_right≤10000/4497<2.224`. Unlike the preceding diameter-only arguments,
it uses the classical theorem that every convex quadrilateral admits a
containing right triangle of at most twice its area. This is attributed to:

W. Mögling, *Über ein Problem von Linderholm: Konvexen Vierecken
umbeschriebene rechtwinklige Dreiecke*, Wissenschaftliche Zeitschrift der
Pädagogischen Hochschule Erfurt/Mühlhausen, Mathematisch-Naturwissenschaftliche
Reihe **27** (1991), 7–19.

The theorem's scope and this bibliographic record were checked again in
the introduction and reference 9 of Thäle's
[primary publisher article](https://link.springer.com/article/10.1007/s00022-025-00783-4).
The original Mögling article was not located or independently read. Its
theorem is a cited input, and the present note does not claim to reproduce
that part of the argument. The parallel-support mixed-area comparison and
the ensuing cap inequalities are supplied in full.

Additional searches for enclosing right triangles, convex quadrilaterals,
Mögling, and the new numerical range did not establish an existing sharp
unrestricted theorem. This remains a limited literature audit. No priority,
best-known-bound, or full-solution claim follows from it.
