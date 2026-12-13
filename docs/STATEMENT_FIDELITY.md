# Statement fidelity

The exact target is Linderholm.SharpConstantWidthTheory in
Linderholm/Definitions.lean. The full source proof is now supplied by
`Linderholm.sharp_constant_width_theory` in Linderholm/SharpConstantWidth.lean.
It remains an uncompiled draft, without a machine-verification claim.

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

The comparator includes the full joint target and both separate sharp theorems, together with eleven geometric/supporting results. The fourteen Solution declarations match the standalone Challenge.

## Formal coverage and verification boundary

The original geometric definitions and quantifiers are unchanged, apart from explanatory comments. In particular, no smoothness, symmetry, finite harmonic support, contact pattern, response estimate, energy inequality, or proximity premise has been added to the final statement.

The actual-body proof chain discharges the analytic estimates before the final theorem: global proximity follows from complete Fourier tails and genuine moment inequalities; local rigidity follows from actual curvature, switch masses, primitive energy, calibrated containing triangles, and the exact cross-energy pairing. Zero moment identifies the reference body, and actual similarities remove the normalizations.

All intended targets now have source proof bodies. This is a coverage statement about an uncompiled draft. Successful parsing, elaboration, tactic execution, transitive axiom checking, comparator acceptance, and kernel verification remain unperformed.
