# Statement fidelity

The exact target is Linderholm.SharpConstantWidthTheory in
Linderholm/Definitions.lean. It is currently a proposition definition, not a
proved theorem.

## Ordinary geometric meaning

- The plane is EuclideanSpace ℝ (Fin 2), with its Euclidean norm.
- A convex body is a compact convex set with nonempty interior.
- Every area is the real value of the actual two-dimensional Lebesgue measure.
- Constant width is quantified over every Euclidean unit direction, using
  the body's support function. No symmetry, smoothness, polygonality, or
  finite harmonic support is built into the definition.
- A right triangle is a vertex and two nonzero orthogonal legs. Its carrier
  is the standard barycentric filled triangle. Containment is set inclusion.
- Isosceles means equality of the two leg lengths.
- The regular Reuleaux heptagon is the explicit intersection of seven unit
  closed disks centered at the vertices of a regular heptagon of diameter one.
- Similarity permits a positive scaling, translation, and any linear
  Euclidean isometry, including reflection.

## Exact constants and quantifiers

The right-triangle target includes existence and uniqueness of the root in
(111/100, 113/100). No arbitrary default value or unproved choice substitutes
for that root.

For each of the two classes the target states: every body admits an actual
containing triangle with the claimed bound; no smaller universal constant
works; and the extremal bodies are exactly the sets similar to the explicit
Reuleaux heptagon. The bound is an existence statement about a triangle,
not just a numerical infimum that might fail to be attained.

Heptagon compactness, convexity, nonempty interior, constant width one and
the exact area identity are separately named geometric facts. The latter
facts are not built into a bespoke definition of the body.

## Newly supplied geometric bridges

The source now drafts actual support separation, similarity and Lebesgue-area
scaling, tightening and cofinality for every enclosing triangle, and attained
minima in both classes. C¹,¹ support and bounded curvature are derived from
arbitrary nonsmooth constant-width bodies. Their area is connected to
support/curvature integrals by actual vertical sections, then to full infinite
Fourier sums.

The explicit seven-disk heptagon has drafted proofs of width one, actual
area, both exact optimal enclosure formulas, and actual attaining triangles.
The scalar root is proved to exist uniquely. These statements do not assume
that the heptagon is globally extremal among all constant-width bodies.

The comparator now includes these actual geometric statements alongside the
original finite/scalar results. Its eleven selected declarations remain
strictly weaker than the unchanged joint sharp target.

## Formal coverage boundary

The finite certificate lemmas and conditional scalar assembly do not prove
the unrestricted geometric target. In particular, a supplied rational table
entry's negativity is different from proving that it bounds the analytic
quantity, and both are different from proving that the analytic model
describes every convex body.

The current draft explicitly records these remaining links. No wrapper
theorem silently adds them as hypotheses while retaining the name or
description of the unconditional geometric result.
