# Lean draft for the refined roof certificate

`Linderholm/UnrestrictedRefinedCertificates.lean` embeds all 64 integer vertices
and all 311 rational row witnesses. It imports the reusable algebraic lemmas
from `UnrestrictedPentagonCertificates`, whose original twelve-row example
is explicitly credited to Seamons. The refined polygon is a new witness
developed from that preprint's 32-gon roof construction.

## Exact targets

The coordinate shoelace area is

\[
A=3142575332998384317298978.
\]

The nominal ratio and product target are

\[
q=\frac{633277}{312500}=2.0264864,
\qquad M=\frac{qA}{2}
=\frac{995060339577608912653072445453}{312500}.
\]

The Lean draft checks the stronger product target `M + 1`. Every row's two
affine coordinate functions is derived from its exact edge point and anchor
vertices. Each individual `rowNNN_checked` proof uses `norm_num` to establish
the coordinate endpoint inequalities, edge parameter bounds, negative or
zero quadratic leading coefficient, and endpoint product inequalities for
`M + 1`. The generic concave quadratic lemma then proves the inequality
throughout the row's closed interval.

The extra unit supplies a uniform positive gap: the geometric source draft
in `UnrestrictedRefinedGeometry` gives actual triangle area at least `2M + 2`.
Once polygon area is identified, this yields a strict ratio above `q` even
after taking an infimum. It does not rely on the invalid
inference that a family of pointwise strict inequalities automatically has
a strict infimum bound.

## Public interfaces

| Declaration | Meaning |
| --- | --- |
| `positive_rows_checked` | All 247 positive-chart rows have explicit arithmetic proofs |
| `negative_rows_checked` | All 64 negative-chart rows have explicit arithmetic proofs |
| `checked_row_sound` | Every point in a certified interval obeys its two coordinate bounds and product bound |
| `positive_chart_covered`, `negative_chart_covered` | The exact intervals cover `[-1,1]` without a gap |
| `chart_certificate` | Either sign and any parameter in `[-1,1]` have an actual edge witness |
| `normalized_dot_X`, `normalized_dot_Y` | Coordinate functions agree with dot products against normalized chart vectors |
| `normalized_product_of_certificate` | The normalized product is at least `M + 1` |
| `vertex_reflection` | Vertical reflection permutes vertex indices by `i ↦ 3 − i` in `Fin 64` |
| `shoelace_value` | The exact coordinate shoelace expression equals `A` |
| `certified_ratio_gt_lower` | The uniform certified ratio strictly exceeds `q` |
| `lowerRatio_gt_published_upper` | `q` exceeds the previously published 32-gon upper bound `2.026486` |
| `upper_vertex_bounds` | All vertices satisfy the two inequalities defining a simple containing right triangle |
| `upper_triangle_perpendicular`, `upper_triangle_area_value` | Exact coordinate right-angle and area calculations |
| `upper_ratio_lt_decimal` | That triangle's coordinate area ratio is below `2.0264865` |

The triangle data are `(0,-10^12)` and `(±2523566217182,1523566217182)`.
The two leg vectors are perpendicular, and its coordinate area is
`6368386452502269192021124`.

## Verification boundary

The generated source contains separate proof bodies for all 311 rows rather
than a single computation over an external certificate. It does not read the
JSON at elaboration time and does not assume saved polynomial coefficients
or minima. Exact rational checks during development confirmed every row at
the strengthened target, the interval endpoints, reflection, shoelace area,
and upper-triangle data. The affine and quadratic interpolation identities
were independently expanded symbolically.

No Lean or Lake execution, build, compilation, kernel replay, Comparator run,
or CI was performed. The module is an uncompiled source draft. Scalar
certificate completion is distinct from the final actual-body ratio theorem.
The `UnrestrictedCharts` and `UnrestrictedRefinedGeometry` modules now supply
arbitrary-triangle normalization, convex-hull witness containment, reflection,
and both actual containing-triangle bounds. Equality of polygon coordinate
area with its Lebesgue measure remains to be supplied before a full formal
geometric counterexample can be claimed.
