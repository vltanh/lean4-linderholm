# Unrestricted right-triangle enclosures

For a planar convex body K, put

\[
m(K)=\min\{A(T):K\subseteq T,\ T\text{ a right triangle}\},\qquad
R(K)=m(K)/A(K),\qquad C_* = \sup_K R(K).
\]

**The sharp unrestricted constant is not determined in this work.** The
current proved bracket is

\[
\boxed{2.02648738<C_*<\frac94=2.25.}
\]

The lower endpoint comes from the exact continuum construction. The new
upper endpoint has a complete hand proof for every planar convex body,
using a diameter, four corner-product triangles, and one cap inequality
proved entirely by squares and factorizations. Equality in the diameter-frame
bound forces a rhombus, which has a better triangle in another orientation;
the proved attainment of `C_*` then gives the strict upper inequality.
This improves the earlier `12/5` bound and the previously recorded composite
bound of about 2.828426389;
no claim to the best bound in the literature is made. A numerical roof-family candidate has ratio approximately
2.02648739024; that value is not asserted to equal C_*.

## Literature and attribution

Linderholm's original question was whether C_*≤2. John W. G. Seamons's
**10 November 2026 preprint**, [DOI 10.5281/zenodo.24095174](https://doi.org/10.5281/zenodo.24095174),
gives an exact pentagonal counterexample. We read the primary paper and
checked its printed certificate. It is an unrefereed preprint; no independent
peer review or Lean verification was located. The original disproof and
point-product method are credited to that source. The earlier description of
the factor-two assertion as open was out of date.

The constant-width statements in PR #1 concern a different, smaller class
and are preserved. See the [literature audit](literature-audit.md).

## 1. A continuum obstruction with an exact minimum

The [complete continuum proof](continuum-sharp-candidate.md) defines a
reflection-symmetric convex body using a central quartic arc, outer parabolic
arcs, two kinds of tangent segments, straight flanks, and a base. It proves

\[
m(K)=2M,\qquad
M=\frac{6903991800306783}{2168041202500000},\qquad
R(K)>\frac{101324369}{50000000}=2.02648738.
\]

![Continuum body, its minimum right triangle, and the two tangent joins](figures/continuum-roof.svg)

The upper triangle is explicit. Every orientation is covered by continuous
point-product envelopes and concave quadratic inequalities. The exact area
formula is bounded above by a displayed rational polynomial majorant and
rational endpoint substitutions. No numerical optimizer or angle mesh is a
proof premise. The companion `--certify` command only replays those exact
arithmetic checks.

Numerical evaluation of this **fixed rational body** gives
R≈2.026487389686216. Optimizing its two shape parameters numerically gives
R≈2.026487390240976. Neither numerical calculation proves optimality within
the family or over all bodies.

The earlier [integer 64-gon](refined-roof.md), with
2.0264864<R(P64)<2.0264865, remains as an independently certified finite
witness. Its 311 rational rows and the original source draft are preserved.

## 2. Global results beyond a single construction

The [complete `9/4` pen-and-paper proof](sharp-two-cap-bound.md) normalizes
a diameter-aligned bounding rectangle to the unit square with a full
horizontal chord. The minimum `M` of its four corner-product maxima supplies
an actual right triangle of area `2M`. For a concave cap of baseline height
`c`, area `I`, and both product maxima at least `M`, the proof establishes

\[
I\ge M\Phi(c),\qquad \Phi(c)=\frac{4(1-c)^2}{(2-c)^2}.
\]

The two cap estimates and the exact identity

\[
\Phi(c)+\Phi(1-c)-\frac89
=\frac{4(2c-1)^4}{9(2-c)^2(1+c)^2}
\]

give `A≥8M/9` and hence the `9/4` enclosure. This constant is sharp for
triangles whose legs follow a diameter frame: a square realizes equality.
The equality analysis also shows why this is **not** the sharp unrestricted
constant: the original equality bodies are rhombi and admit enclosures of
area at most twice their area in other orientations. No angle mesh,
numerical minimization, or finite-contact assumption enters the proof.

The [frame-obstruction note](frame-obstructions.md) shows that selecting a
globally minimum-area bounding rectangle also cannot settle the sharp
problem: an explicit pentagon requires ratio `(4+8√2)/7≈2.18767` in that
frame while admitting an oblique right triangle of ratio below `2`.
An accompanying thin-body argument rules out a fixed positive averaging
shortcut. These are limitations of the methods, not stronger unrestricted
lower constructions.

The earlier [12/5 geometric proof](universal-upper-continuation.md) and
[four-region scalar proof](cap-inequality-audit.md) are retained, together
with their existing supporting Lean draft. The new `9/4` result is supplied
as a pen-and-paper proof first; no Lean source was added for it.

The [prescribed-side and thin-body proof](prescribed-side-and-flat-limit.md)
establishes the following.

- For any prescribed side direction, the two least enclosing triangle areas
  on the opposite parallel support lines satisfy T₋T₊≤4A(K)². In particular,
  one such triangle has area at most 2A(K). Its other angles are unrestricted.
- If D is a diameter and w is the thickness perpendicular to that diameter,
  then w/D≤1/2 implies R(K)≤2(1+4(w/D)²). Thus degeneration to a segment has
  limiting ratio at most 2.
- Since an explicit body has ratio greater than 2, **the global supremum C_*
  is attained by a nondegenerate convex body**. A maximizing sequence cannot
  escape by becoming arbitrarily thin.
- A finite rational grid family yields computable numbers G_N with
  G_N≤C_*≤(1+162/N)²G_N. This is an exact finite-accuracy reduction; no grid
  enumeration has been carried out.

The [global extremality note](sharp-global-analysis.md) additionally proves:

- Every local maximizer is the convex hull of the complete contact faces of
  all its minimum enclosing right triangles. Finitely many minimizing
  triangles force a polygon; no fixed number of triangles is assumed.
- A smooth positively curved maximizer satisfies an explicit measure balance
  over its active triangles.
- If C_N is the supremum over polygons with at most N vertices, then

  \[
  C_{2m}\le C_*\le
  \left(1-\frac{4\pi^2}{m^2}\right)^{-2}C_{2m}\qquad(m\ge7).
  \]

  Each fixed C_N is real algebraic in principle by real quantifier
  elimination. No such global optimization has been executed.

These reductions apply without reflection symmetry or constant width. They
do not imply that a roof is the extremizer, and the finite searches are not
claimed practical at the accuracy needed to determine the displayed digits.

## 3. Exact optimality with fixed contacts

The [fixed-contact and curvature proof](extremal-stationarity.md) supplies
an explicit inner trapezoid `P₄` and outer pentagon `Q`, both defined from
the rational continuum body's four base and shoulder anchors. It proves

\[
P_4\subseteq L\subseteq Q
\quad\Longrightarrow\quad
R(L)\le R(K_0),\qquad
R(L)=R(K_0)\Longleftrightarrow L=K_0.
\]

The competitors include all convex bodies between these two polygons:
asymmetry, arbitrary convex boundary changes, and a smaller minimum
enclosing-triangle area are allowed. The proof forces a parameterized
quartic/parabolic envelope into every competitor, then controls the area's
change by `1089/1250` times the change in its half-triangle-area parameter.
This proves exact optimality after the anchors and cage supports are fixed.
It does not show that an unrestricted maximizer can be placed in this class.

![The inner trapezoid, continuum maximizer, and outer pentagon defining the fixed class](figures/fixed-cage.svg)

The same note proves a necessary curvature-measure obstacle condition for
every unrestricted local maximizer, allowing flat faces and corners. The
obstacle vanishes for strictly convex maximizers, extending the earlier
smooth positive-curvature measure balance. These first-order conditions do
not establish global optimality of the candidate.

## 4. Earlier geometric tools retained

For every fixed rational polygon, a minimum enclosing right triangle has a
side flush with a polygon edge. Its exact minimum follows from rational
candidates and quartic equations, with contact ties and aspect limits
included. See [the polygon reduction](geometry-reduction.md).
Bose–De Carufel (2014) already give a general prescribed-angle polygon
algorithm; no new algorithmic complexity result is claimed.

The [explicit smoothing construction](smooth-counterexamples.md) gives a
reflection-symmetric body with real-analytic boundary, strictly positive
curvature, and R>2.02. Homothetic sandwich estimates and Hausdorff continuity
show that the unrestricted supremum is unchanged when restricted to analytic
positively curved bodies. This does not say that the supremum is attained
inside that smooth subclass.

The [broader numerical search](global-search-notes.md) tests asymmetric
polygons, Fourier radial shapes, affine changes, and independent roof
vertices. No better unrelated construction was found. A reported optimizer
improvement failed complete orientation validation and is explicitly rejected.
Failure to find a larger ratio is not a global upper bound.

The [support-height continuation](beyond-roof-search.md) also allows
independent asymmetric support changes and corner splitting. It found no
stronger validated example. Its numerical first-variation values and dual
multipliers are recorded as exploration, not as exact optimality evidence.

## Formalization scope

[Unrestricted.lean](../../Unrestricted.lean) is a separate, **partial and
uncompiled** aggregate. It supplies all 311 polygon row proofs, complete
chart/reflection coverage, actual convex-hull witnesses, an absolute area
lower bound for all containing triangles, an actual upper triangle with its
Lebesgue area, and smoothing inclusions. Supporting modules supply the
continuum rational endpoint/interval inequalities, thin-body algebra, and
scalar identities and inequalities from the two-cap upper bound.

The new continuum body's construction and area integration, the
prescribed-side geometric theorem, the `9/4` upper bound and equality analysis,
the earlier body-level `12/5` bound, fixed-cage
optimality, curvature obstacle, and the global attainment/contact/finite
approximation theorems remain written proofs. The polygon's shoelace value
also still needs identification with its actual convex-hull Lebesgue measure
in Lean. No scalar lemma is presented as a completed body-level theorem.

The six existing independent [Challenge](../../UnrestrictedChallenge.lean)/
[Solution](../../UnrestrictedSolution.lean) statements and
[comparator](../../unrestricted-comparator.json) remain unchanged.
See [STATUS.md](STATUS.md) and [STATIC_REVIEW.md](STATIC_REVIEW.md).

**No Lean/Lake execution, build, compilation, Comparator, kernel replay, or
CI was performed.** Source review and exact rational replay are separate
from kernel verification. No Palomar acceptance or independent human peer
review is claimed.

## What would identify the sharp constant?

A universal upper inequality must meet a lower construction, or the actual
maximizers must be classified and optimized globally. The contact-hull
theorem and finite-accuracy reductions make those tasks more concrete; they
do not finish them. Reflection symmetry, the present contact pattern, and
optimality of the joined roof remain unproved restrictions.

The earlier upper bound follows from combining Fodor–Grundbacher's
[quadrangle approximation theorem](https://arxiv.org/abs/2506.05185) with
Mögling's factor-two theorem for quadrilaterals, as reported by
[Thäle](https://doi.org/10.1007/s00022-025-00783-4). We did not newly prove
either input or establish that this composite bound is the best available
in the literature. Both the `12/5` and `9/4` hand proofs are independent of
those inputs.

## Reading order

1. [Exact continuum witness and complete hand proof](continuum-sharp-candidate.md).
2. [Complete `9/4` pen-and-paper proof and equality classification](sharp-two-cap-bound.md).
3. [Prescribed side, thin bodies, attainment, and finite grid error](prescribed-side-and-flat-limit.md).
4. [Global contact conditions and polygon approximation](sharp-global-analysis.md).
5. [Fixed-cage optimum and nonsmooth curvature condition](extremal-stationarity.md).
6. [Earlier 64-gon proof](refined-roof.md), [polygon reduction](geometry-reduction.md),
   and [analytic smoothing](smooth-counterexamples.md).
7. [Literature audit](literature-audit.md), [numerical audit](global-search-notes.md),
   [support-height search](beyond-roof-search.md),
   and [formalization boundaries](STATUS.md).
