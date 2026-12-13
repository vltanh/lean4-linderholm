# Unrestricted right-triangle enclosures

## Corrected problem status

For a planar convex body K define

\[
m(K)=\min\{A(T):K\subseteq T,\ T\text{ a right triangle}\},\qquad
R(K)=m(K)/A(K),\qquad C_{\rm right}=\sup_K R(K).
\]

Linderholm's original question asks whether C_right≤2. That assertion already
has an exact counterexample in John W. G. Seamons's **10 November 2026
preprint**, [DOI 10.5281/zenodo.24095174](https://doi.org/10.5281/zenodo.24095174).
We downloaded and read the primary paper and checked its printed pentagon
certificate. It is an unrefereed preprint; no independent peer review or Lean
verification was located. Our earlier description of the unrestricted
factor-two assertion as open was out of date.

The research target is now the **best unrestricted constant C_right and its
extremal bodies**. The constant-width statements in the earlier PR address a
different, smaller class and are preserved.

## Results of this attack

### 1. A stronger explicit unrestricted witness

The new integer-coordinate 64-gon satisfies

\[
\boxed{2.0264864<R(P_{64})<2.0264865.}
\]

Thus C_right>633277/312500. The complete proof, all vertices, the exact
containing triangle, and the finite rational certificate are in
[refined-roof.md](refined-roof.md).

The improvement is small but strict. The new lower bound exceeds the ratio
of an explicit triangle enclosing Seamons's particular 32-gon:

\[
\frac{633277}{312500}
>\frac{6368386456630823524}{3142577444171462949}
=2.026485128772965\ldots.
\]

This proves that the new polygon is a stronger obstruction than that cited
polygon. It does not establish an exhaustive priority claim or optimality
among all convex bodies. The original disproof and the point-product
certificate method are credited to Seamons.

The certificate has 311 rows covering every orientation. Each row consists
of two affine coordinate bounds and a concave quadratic. Exact endpoint
inequalities prove its entire closed interval. A uniform positive margin
survives the infimum over triangles. Numerical search supplied the witness;
the proof uses the frozen integer coordinates and rational rows.

### 2. Smoothness does not restore factor two

The [explicit smoothing construction](smooth-counterexamples.md) gives a
reflection-symmetric convex body with **real-analytic boundary and strictly
positive curvature everywhere** for which R>2.02. The body is defined by one
explicit sum-of-exponentials inequality and is squeezed between the published
pentagon and a homothetic copy of ratio 999/1000.

More generally, if o+t(K−o)⊆L⊆K then R(L)≥t²R(K). A quantitative Hausdorff
continuity estimate and polygon approximation show

\[
\sup_{K\text{ convex body}}R(K)
=\sup_{K\text{ analytic boundary, positive curvature}}R(K).
\]

Consequently the new strict lower bound 2.0264864 can also be attained as a
strict obstruction by a sufficiently close analytic smoothing of P64. The
simple five-exponential example is retained for its explicit equation and
short rational estimates; its stated 2.02 bound is not its exact optimum.

### 3. An exact finite reduction and a smaller analytic model

For any fixed rational polygon, a minimum enclosing right triangle has a
side flush with a polygon edge. Flush-leg candidates are rational; the
remaining stationary parameters satisfy explicit quartic equations.
[geometry-reduction.md](geometry-reduction.md) proves the exhaustive reduction,
including contact ties and aspect limits. A general prescribed-angle polygon
algorithm already exists in Bose–De Carufel (2014); no new algorithmic
complexity result is claimed.

The same note derives two exact active-envelope equations: a central quartic
roof and two outer parabolic arcs. These explain the successful refinement
and give a tractable next research family. Global compatibility of the arcs,
all transition orientations, and extremality over arbitrary bodies remain
unproved. The finite polygon certificate does not depend on those conjectural
global properties.

## Formalization scope

The new source is a separate aggregate, [Unrestricted.lean](../../Unrestricted.lean).
It supplies:

- all 311 arithmetic row proofs and complete two-chart coverage;
- the reflection/leg-exchange reduction for arbitrary actual right triangles;
- actual convex-hull membership of every edge witness;
- an absolute lower area bound for every containing triangle and an actual
  upper triangle whose Lebesgue area is proved in the draft;
- exact smoothing inclusions, symmetry, Hessian-form positivity, and actual
  body similarity-sandwich transfer;
- the algebraic identities underlying the polygon reduction and roof curves.

There are six matching independent Challenge/Solution statements in
[UnrestrictedChallenge](../../UnrestrictedChallenge.lean),
[UnrestrictedSolution](../../UnrestrictedSolution.lean), and
[the comparator configuration](../../unrestricted-comparator.json).

**The new formalization is partial and uncompiled.** The polygon's computed
shoelace area is not yet identified with its convex hull's Lebesgue measure
in Lean. Analytic implicit-function and curvature conclusions also remain
outside the source proofs. These are explicit boundaries; no missing theorem
is supplied as an axiom or assumed in a falsely labeled final result.
See [STATUS.md](STATUS.md).

No Lean/Lake execution, build, compilation, Comparator run, kernel replay,
transitive axiom audit, or CI was performed. Exact rational development checks
and source inspection do not replace those steps.

## Remaining mathematical problem

The exact value of C_right and its extremizers remain undetermined. A useful
literature-derived upper bound is

\[
C_{\rm right}\le 2(1-2.6\cdot10^{-7})\sqrt2.
\]

This follows by combining Fodor–Grundbacher's
[quadrangle approximation theorem](https://arxiv.org/abs/2506.05185) with
Mögling's factor-two theorem for quadrilaterals, as reported by
[Thäle](https://doi.org/10.1007/s00022-025-00783-4). We did not newly prove
either input or establish that this composite bound is the best available
unrestricted upper bound.

The next substantial step is a global structural or variational reduction
that applies to every convex body, or a substantially stronger universal
upper bound. Refining one roof polygon alone does not supply either.

## Reading order

1. [Literature audit and attribution](literature-audit.md).
2. [New 64-gon: complete proof and certificate](refined-roof.md).
3. [Polygon reduction and quartic/parabolic envelopes](geometry-reduction.md).
4. [Explicit analytic counterexamples and continuity](smooth-counterexamples.md).
5. [Formalization status](STATUS.md) and [certificate source mapping](refined-lean-certificates.md).
6. [Search notes](search-notes.md), distinguishing numerical exploration from proof.
