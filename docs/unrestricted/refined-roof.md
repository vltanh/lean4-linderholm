# A refined roof polygon with a stronger unrestricted obstruction

## Result and scope

Let `P64` be the convex hull of the 64 integer points in the accompanying
[exact certificate](../../research/unrestricted/refined_roof_64_certificate.json).
The points are listed again below. For a planar convex body `K`, write

\[
 R(K)=\inf\{A(T)/A(K): T\text{ is a right triangle containing }K\}.
\]

The explicit finite rational certificate gives

\[
 \boxed{\frac{633277}{312500}<R(P_{64})
 <\frac{4052973}{2000000}},
 \qquad
 \boxed{2.0264864<R(P_{64})<2.0264865}.
\]

![The refined 64-gon inside its explicit right triangle, with a vertically stretched central roof comparison against the published 32-gon.](figures/refined-roof.svg)

*Left: the exact-coordinate body and containing triangle at equal axis scales.
Right: one central roof corner, with the vertical scale explicitly stretched
and a common reference height subtracted. The figure illustrates the
construction; the rational certificate proves the bound.*

The infimum ranges over all orientations, placements, and positive leg lengths.
The lower bound is not inferred from angular sampling. The proof below reduces
it to 311 fully specified concave quadratic inequalities with rational
coefficients. All of those inequalities are included in the JSON. Their
endpoint checks have been replayed using exact rational arithmetic; no Lean
execution, compilation, or kernel verification was performed.

This improves the particular polygonal witnesses in John W. G. Seamons,
*[A Pentagonal Counterexample to the Linderholm Conjecture]*,
10 November 2026, [Zenodo record 24095174](https://zenodo.org/records/24095174),
Sections 7–8 and its companion `polygon32.json`. The counterexample to the
factor-two conjecture and the point-product certification method are due to
that source. Our contribution here is the refined explicit witness and its
stronger lower bound. We make no global optimality claim, no claim that this is
the largest lower bound obtainable by other constructions, and no exhaustive
priority claim.

In particular, the source supplies a right triangle enclosing its 32-gon with
area ratio

\[
 U_{32}=\frac{6368386456630823524}{3142577444171462949}
       =2.026485128772965\ldots.
\]

The improvement is strict even relative to that upper bound:

\[
 \frac{633277}{312500}-U_{32}
 =\frac{1248415439190703873}{982055451303582171562500}>0.
\]

Thus the new witness has a larger minimum enclosure ratio than that particular
32-gon, rather than merely a better lower certificate for the same body.

## 1. Polygon and exact area

The canonical coordinates are integers. Dividing every coordinate by `10^12`
is useful for visual comparison, but scale is irrelevant to the ratio.
The point list is in counterclockwise order. For each directed edge, every
listed point is on its left closed half-plane, and each consecutive turn is
strictly positive. Those are direct integer determinant inequalities. They
establish that the list traces the boundary of a nondegenerate convex polygon.
The list is invariant under `(x,y) ↦ (−x,y)`.

The shoelace sum gives the exact area

\[
 A=A(P_{64})=3142575332998384317298978.
\]

Set

\[
 q=\frac{633277}{312500},\qquad
 M=\frac{qA}{2}
 =\frac{995060339577608912653072445453}{312500}.
\]

The integer determinant, reflection, and shoelace identities are checked by the
independent replay script. They are elementary finite identities, not a
geometric hypothesis assumed by the conclusion.

## 2. The point-product lemma

Let a right triangle have right-angle vertex `r`, inward orthonormal leg
directions `u,v`, and leg lengths `L,H>0`. If `z` lies in the triangle, put

\[
 x=(z-r)\cdot u,\qquad y=(z-r)\cdot v.
\]

Then `x,y≥0` and `x/L+y/H≤1`. Therefore

\[
 \frac{4xy}{LH}\le\left(\frac{x}{L}+\frac{y}{H}\right)^2\le1,
 \qquad A(T)=\frac{LH}{2}\ge2xy.                    \tag{1}
\]

More generally, take any two points `p_i,p_j` of the polygon and any point `z`
of the polygon. Because the triangle contains all three points,

\[
 (z-r)\cdot u\ge(z-p_i)\cdot u,
 \qquad
 (z-r)\cdot v\ge(z-p_j)\cdot v.
\]

Whenever both right-hand sides are nonnegative, their product is a lower bound
for `xy`. The chosen vertices need not actually be the supporting contacts.
This observation makes a row valid for an entire orientation interval even
when the actual contacts change within it.

## 3. Two charts and reflection cover every triangle

Order the two legs so that their unit directions form a positively oriented
frame. For `s∈{1,−1}` and `−1≤t≤1`, set

\[
 U_s(t)=s(1,t),\qquad V_s(t)=s(-t,1).
\]

They are perpendicular and have common squared length `1+t²`. The normalized
frame is `u=U_s/√(1+t²), v=V_s/√(1+t²)`.
The positive chart covers first-leg angles from `−π/4` to `π/4`. The negative
chart covers angles from `3π/4` to `5π/4`.

Let `S(x,y)=(−x,y)`. Reflecting a containing triangle and exchanging its legs
changes its positively oriented frame to `(Sv,Su)`. Its first-leg angle becomes
`π/2−θ` modulo `2π`. Since `S(P64)=P64`, this operation preserves containment
and area. The images of the two checked charts cover the other two quarters of
the orientation circle. Opposite apex corners are not identified: both signs
are explicitly checked.

Consequently, a bound for every row in both charts is a bound for every right
triangle containing `P64`.

## 4. What each certificate row proves

A row consists of a rational closed interval `[l,r]`, three vertex indices
`i,j,k`, and a rational number `τ∈[0,1]`. Vertex indices start at zero and are
interpreted modulo 64. Define

\[
 z=(1-\tau)p_k+\tau p_{k+1}\in P_{64},
\]

\[
 X(t)=(z-p_i)\cdot U_s(t)=x_0+x_1t,
 \qquad
 Y(t)=(z-p_j)\cdot V_s(t)=y_0+y_1t,
\]

\[
 Q(t)=X(t)Y(t)-M(1+t^2)=c+bt+at^2.                 \tag{2}
\]

The JSON includes both the row inputs and the reconstructed coefficients:
`X=[x0,x1]`, `Y=[y0,y1]`, and `Q=[c,b,a]`.
Every one of the 311 rows satisfies the following exact rational inequalities:

\[
 X(l),X(r),Y(l),Y(r)\ge0,\qquad
 a<0,\qquad Q(l),Q(r)>0.                           \tag{3}
\]

An affine function nonnegative at both endpoints is nonnegative throughout the
interval. A concave quadratic takes its minimum on a closed interval at an
endpoint. Thus (3) proves `X,Y≥0` and `Q>0` on the whole interval, including all
untested irrational parameters.

The 247 positive-chart rows partition `[-1,1]` without gaps. The 64
negative-chart rows do the same. Adjacent rows share an endpoint, so there is
no issue with open boundary directions.

For a triangle whose normalized frame belongs to this row, (1) and (2) give

\[
 A(T)\ge\frac{2X(t)Y(t)}{1+t^2}
      =2M+\frac{2Q(t)}{1+t^2}>qA.                  \tag{4}
\]

The fixed edge point in a row is allowed to differ from the point in another
row. Each is contained in the same polygon, so this introduces no restriction
on the enclosing triangle.

### A uniform strict margin for the infimum

Strict inequalities for each triangle alone would not suffice to make the
infimum strictly larger than `q`. Here the finite certificate supplies a
uniform margin. The smallest of the 622 endpoint values is

\[
 m=\frac{10752307858731134617346379786731}{335544320000000}>0.
\]

Since `1+t²≤2`, (4) gives, uniformly for every containing triangle,

\[
 A(T)\ge qA+m.
\]

Therefore

\[
 R(P_{64})\ge q+\frac mA>q.
\]

The additional ratio margin `m/A` is approximately `1.01968516666×10^(−8)`.
The claimed lower bound only uses its positivity.

## 5. Explicit upper triangle

Put

\[
 a_0=10^{12},\qquad H_0=1523566217182.
\]

Every listed vertex satisfies `y≤H0` and `|x|≤y+a0`. Hence the triangle

\[
 (0,-1000000000000),\quad
 (2523566217182,1523566217182),\quad
 (-2523566217182,1523566217182)
\]

contains the polygon. Its equal legs meet at a right angle at the first vertex.
Its exact area is `(a0+H0)²=6368386452502269192021124`. Thus

\[
 R(P_{64})\le
 \frac{3184193226251134596010562}{1571287666499192158649489}
 =2.026486488846103\ldots
 <\frac{4052973}{2000000}.
\]

No claim that this triangle is the exact minimizer is needed.

## 6. How the witness was discovered

This section explains the construction. It is not a premise of the exact
certificate, which depends only on the final integer points and rational rows.

Normalize the two base endpoints to `(-1,0)` and `(1,0)`. For a positively
oriented frame `u=(cosθ,sinθ)`, `v=(−sinθ,cosθ)`, the lower coordinate bounds at
a roof point `(x,y)` supplied by those two base points have product

\[
 X Y
 =y+\frac{1-x^2+y^2}{2}\sin2\theta+xy\cos2\theta.  \tag{5}
\]

The maximum of the right-hand side over `θ` is

\[
 y+\frac12\sqrt{(1-x^2+y^2)^2+4x^2y^2}.
\]

Equating this to a product level `M0` and simplifying gives the quartic curve

\[
 \boxed{(x^2+y^2-1)^2=4M_0(M_0-2y)}.              \tag{6}
\]

On the upper branch used here, `y(0)=√(2M0)−1`, and implicit differentiation
with `q0=x²+y²−1` gives

\[
 y'=-\frac{xq_0}{yq_0+2M_0}.
\]

The source's 32-gon has a central roof close to a polygon circumscribed about
this curve. Adding tangent half-planes removes small corner triangles while
retaining the intended envelope. We used `M0=3.184193226`, the 33 abscissae
uniformly spaced from `−0.22` to `0.22`, and an outward vertical offset of
`10^(−10)` for the discovery tangents. We intersected those half-planes with
the published 32-gon, rounded to a grid of size `10^(−12)`, imposed exact
reflection symmetry, and took the exact integer convex hull. This produced
the frozen 64-point list.

This derivation suggests a continuum model with a central quartic arc and
other active-envelope branches. We do not claim that this curve, the particular
refinement, or any fixed number of vertices is globally extremal.

## 7. Files, checking, and verification boundary

- [Frozen exact data](../../research/unrestricted/refined_roof_64_certificate.json):
  64 vertices and all 311 rational rows, including coefficients and endpoint minima.
- [Independent exact replay](../../research/unrestricted/replay_refined_roof.py):
  uses only Python's standard-library integers and fractions; independently
  reconstructs every row, tests convexity, symmetry, area, interval coverage,
  signs, and the comparison with the published witness.
- [Discovery reconstruction](../../research/unrestricted/construct_refined_roof.py):
  optional NumPy/SciPy construction followed by rational certificate generation.
  The frozen JSON is canonical; numerical reconstruction can change the last
  grid unit across platforms, and any newly generated certificate must be checked.
- [Exploratory polygon search](../../research/unrestricted_search.py):
  numerical search and independent finite-candidate calculations. Its numerical
  answers are not used as proof premises.

The [plot script](../../research/unrestricted/plot_refined_roof.py) reproduces
this SVG and its small PNG companion directly from the frozen integer
coordinates and the cited published coordinates. It does not change the
certificate.

The proof consists of the elementary geometric argument and the explicit
finite arithmetic certificate. It does not require trusting the discovery
optimizer. It is longer than the source's twelve-row pentagon argument and is
not presented as a short hand proof. The certificate can be checked directly
by rational arithmetic; the provided script is a development aid. Any Lean
translation is separately an uncompiled source draft until elaboration and
kernel verification have actually been run.

## Appendix: exact integer vertices

The following table uses the same zero-based order as the certificate.

| Index | x | y |
|---:|---:|---:|
| 0 | -1091968785000 | 1469472656000 |
| 1 | -1000000000000 | 0 |
| 2 | 1000000000000 | 0 |
| 3 | 1091968785000 | 1469472656000 |
| 4 | 349869742000 | 1513802973000 |
| 5 | 328918963000 | 1514981454000 |
| 6 | 305114055000 | 1516208895000 |
| 7 | 281551473000 | 1517313391000 |
| 8 | 258227939000 | 1518297352000 |
| 9 | 245278210000 | 1518782967000 |
| 10 | 224508512750 | 1519550298402 |
| 11 | 213133330481 | 1519953314773 |
| 12 | 205292069284 | 1520213101431 |
| 13 | 198425543321 | 1520438409281 |
| 14 | 185632398943 | 1520833054781 |
| 15 | 177360742500 | 1521069465683 |
| 16 | 170492488875 | 1521262635443 |
| 17 | 158131411691 | 1521588072918 |
| 18 | 149247330506 | 1521802067507 |
| 19 | 142376841122 | 1521963094474 |
| 20 | 130630374403 | 1522219863355 |
| 21 | 120975412861 | 1522409506152 |
| 22 | 114102449026 | 1522538374187 |
| 23 | 103129293887 | 1522729687044 |
| 24 | 92570793947 | 1522890556653 |
| 25 | 85696836470 | 1522987221777 |
| 26 | 75628177974 | 1523118568703 |
| 27 | 64063904287 | 1523244166305 |
| 28 | 57189730595 | 1523308611642 |
| 29 | 48127035362 | 1523387294344 |
| 30 | 35487354245 | 1523469549184 |
| 31 | 28614036572 | 1523501767869 |
| 32 | 20625875426 | 1523536409361 |
| 33 | 6875292018 | 1523566217182 |
| 34 | -6875292018 | 1523566217182 |
| 35 | -20625875426 | 1523536409361 |
| 36 | -28614036572 | 1523501767869 |
| 37 | -35487354245 | 1523469549184 |
| 38 | -48127035362 | 1523387294344 |
| 39 | -57189730595 | 1523308611642 |
| 40 | -64063904287 | 1523244166305 |
| 41 | -75628177974 | 1523118568703 |
| 42 | -85696836470 | 1522987221777 |
| 43 | -92570793947 | 1522890556653 |
| 44 | -103129293887 | 1522729687044 |
| 45 | -114102449026 | 1522538374187 |
| 46 | -120975412861 | 1522409506152 |
| 47 | -130630374403 | 1522219863355 |
| 48 | -142376841122 | 1521963094474 |
| 49 | -149247330506 | 1521802067507 |
| 50 | -158131411691 | 1521588072918 |
| 51 | -170492488875 | 1521262635443 |
| 52 | -177360742500 | 1521069465683 |
| 53 | -185632398943 | 1520833054781 |
| 54 | -198425543321 | 1520438409281 |
| 55 | -205292069284 | 1520213101431 |
| 56 | -213133330481 | 1519953314773 |
| 57 | -224508512750 | 1519550298402 |
| 58 | -245278210000 | 1518782967000 |
| 59 | -258227939000 | 1518297352000 |
| 60 | -281551473000 | 1517313391000 |
| 61 | -305114055000 | 1516208895000 |
| 62 | -328918963000 | 1514981454000 |
| 63 | -349869742000 | 1513802973000 |
