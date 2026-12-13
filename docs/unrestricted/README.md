# Unrestricted right-triangle enclosures

For a planar convex body K, put

\[
m(K)=\min\{A(T):K\subseteq T,\ T\text{ a right triangle}\},\qquad
R(K)=m(K)/A(K),\qquad C_* = \sup_K R(K).
\]

**The sharp unrestricted constant is not determined in this work.** The
current proved bracket is

\[
\boxed{2.02648738<C_*\le2(1-2.6\cdot10^{-7})\sqrt2
\approx2.828426389.}
\]

The lower endpoint is improved here by an exact continuum construction. The
upper endpoint is a literature-derived bound described below, not a matching
sharp inequality. A numerical roof-family candidate has ratio approximately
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

## 3. Earlier geometric tools retained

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

## Formalization scope

[Unrestricted.lean](../../Unrestricted.lean) is a separate, **partial and
uncompiled** aggregate. It supplies all 311 polygon row proofs, complete
chart/reflection coverage, actual convex-hull witnesses, an absolute area
lower bound for all containing triangles, an actual upper triangle with its
Lebesgue area, and smoothing inclusions. Two additional modules supply the
continuum rational endpoint/interval inequalities and thin-body algebra.

The new continuum body's construction and area integration, the
prescribed-side geometric theorem, and the global attainment/contact/finite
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

The upper bound currently recorded follows from combining Fodor–Grundbacher's
[quadrangle approximation theorem](https://arxiv.org/abs/2506.05185) with
Mögling's factor-two theorem for quadrilaterals, as reported by
[Thäle](https://doi.org/10.1007/s00022-025-00783-4). We did not newly prove
either input or establish that this composite bound is the best available
unrestricted upper bound.

## Reading order

1. [Exact continuum witness and complete hand proof](continuum-sharp-candidate.md).
2. [Prescribed side, thin bodies, attainment, and finite grid error](prescribed-side-and-flat-limit.md).
3. [Global contact conditions and polygon approximation](sharp-global-analysis.md).
4. [Earlier 64-gon proof](refined-roof.md), [polygon reduction](geometry-reduction.md),
   and [analytic smoothing](smooth-counterexamples.md).
5. [Literature audit](literature-audit.md), [numerical audit](global-search-notes.md),
   and [formalization boundaries](STATUS.md).
