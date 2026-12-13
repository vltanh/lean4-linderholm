# Definitions and statement correspondence

The geometric target is [Linderholm.SharpConstantWidthTheory](../Linderholm/Definitions.lean).
Its proof entry point is [Linderholm.sharp_constant_width_theory](../Linderholm/SharpConstantWidth.lean).
See [formalization status](../FORMALIZATION_STATUS.md) for verification.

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
(111/100, 113/100).

For each triangle class, the target states that every body has a containing
triangle satisfying the bound, that the constant is optimal, and that the
extremal bodies are precisely the bodies similar to the reference heptagon.

Heptagon compactness, convexity, nonempty interior, constant width one and
the exact area identity are separately named geometric facts. The latter
facts are not built into a bespoke definition of the body.

## Geometric and analytic proof

The support, similarity and tightening theorems connect the formulas
to arbitrary geometric enclosures. The area proof uses vertical sections
and the support and curvature integrals. Complete Fourier series control
the area deficit, including frequencies beyond the finite cutoffs. Local
rigidity uses switch masses, primitive energy and calibrated enclosures.
Zero defect identifies the reference heptagon, and similarity removes the
width and phase normalizations.

The [Comparator configuration](../Palomar/comparator.json) includes the joint target,
the individual sharp bounds, both minimum-attainment results, the precise
heptagon geometry and triangle optima, the root specification, and the area,
projection and scalar bounds. The [Challenge](../Palomar/Challenge.lean) and
[Solution](../Palomar/Solution.lean) share the geometric definitions of the targets.
