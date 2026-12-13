# Unrestricted exploration: what was actually established

## Current outcome

The literature search found an existing counterexample to the original
factor-two conjecture: John W. G. Seamons, *A Pentagonal Counterexample to the
Linderholm Conjecture*, 10 November 2026,
[Zenodo 24095174](https://zenodo.org/records/24095174).
The task therefore changed from trying to prove that false assertion to
improving the explicit obstruction and studying the true universal constant.

The completed result of this search is the [refined 64-gon certificate](refined-roof.md):

\[
 2.0264864<R(P_{64})<2.0264865.
\]

The lower certificate is exact. It exceeds the explicit upper bound for the
published 32-gon, so this is a stronger body, with a small numerical improvement.
No global optimality or best possible number of vertices is claimed.

## Fixed-frame elimination of the aspect ratio

For a compact convex body in supporting coordinates `X,Y≥0`, the exact optimum
among right triangles using those two leg directions is

\[
 2\max_{z\in K}X(z)Y(z).
\]

The point-product inequality gives the lower bound. For the reverse bound, let
`z0` maximize the product, and write `X0=X(z0)>0`, `Y0=Y(z0)>0`. For any `z∈K`,
the segment from `z0` to `z` lies in `K`. Its product has a nonpositive right
derivative at `z0`, so

\[
 Y_0(X(z)-X_0)+X_0(Y(z)-Y_0)\le0.
\]

Thus `X(z)/(2X0)+Y(z)/(2Y0)≤1`. The triangle with leg intercepts `2X0,2Y0`
contains the body and has area `2X0Y0`.

For a polygon, the maximum lies on an edge, and the product along an edge is a
quadratic. This gives an inexpensive exact formula at a fixed numerical
orientation, without numerical optimization over aspect ratios. The identity
and its use for discovery are already present in Seamons's paper; this is an
independent implementation, not an algorithmic novelty claim.

`research/unrestricted_search.py` also implements the separate flush-side
finite candidate reduction: leg-flush orientations, and hypotenuse-flush cells
with a quartic stationary equation. Numerical root finding and floating-point
contact tests are expressly not certificates.

## Exploratory results that are not claimed as theorems

A differential-evolution search in the symmetric pentagon family

\[
 \operatorname{conv}\{(-1,0),(1,0),(b,h),(0,H),(-b,h)\}
\]

found the parameters

`b=1.0829668045825738`, `h=1.4509862115865833`, `H=1.507558166957453`,

with numerical ratio about `2.025058000186`. Several competing enclosure
families nearly agree there. This does not prove optimality even in the
three-parameter family.

A small integer candidate `a=77,b=83,h=111,H=115` has numerical ratio
`2.0247803846876127`, and a larger integer candidate
`a=189,b=205,h=275,H=286` has numerical ratio `2.0249971665591064`.
They were not selected as the principal deliverable because the published
32-gon already has a larger ratio. No complete exact global certificate for
these two pentagons is included in this PR.

The selected construction instead clips central roof corners of the published
32-gon using tangent lines to the quartic support-envelope curve

\[
 (x^2+y^2-1)^2=4M(M-2y).
\]

A 64-vertex refinement was frozen at integer coordinates, and a fresh complete
orientation certificate was generated and independently replayed. Its proof
uses no property of a floating-point curve fit. The exact witness and all
checks are recorded in [the proof](refined-roof.md).

## Verification and reproduction

The independent frozen-certificate replay uses only standard-library rational
arithmetic:

```text
python research/unrestricted/replay_refined_roof.py
```

Optional discovery reconstruction requires NumPy and SciPy and writes a new
certificate rather than overwriting the frozen one:

```text
python research/unrestricted/construct_refined_roof.py NEW_CERTIFICATE.json
```

Floating-point reconstruction can change a coordinate by a final grid unit
across environments. The frozen JSON defines the mathematical witness. Any
newly generated file must be independently replayed.

No Lean, Lake, compilation, build, Comparator, kernel replay, or CI was run.
