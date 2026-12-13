# Sharp constant-width triangle enclosures

[![Lean CI](https://github.com/vltanh/lean4-linderholm/actions/workflows/lean.yml/badge.svg)](https://github.com/vltanh/lean4-linderholm/actions/workflows/lean.yml)

For a planar convex body of positive constant width, consider the least area
of a containing right triangle as a multiple of the body's Lebesgue area.
The proof gives a sharp bound for arbitrary right triangles and another
when the legs must have equal length.

| Enclosure class | Sharp factor (approximate) | Equality bodies |
| --- | ---: | --- |
| Right triangle | 1.87596216939762040335… | Regular Reuleaux heptagons up to similarity |
| Isosceles right triangle | 1.8841974735258338… | Regular Reuleaux heptagons up to similarity |

Trigonometric expressions define the constants exactly. The arbitrary-right
factor uses a root isolated in a rational interval. Both enclosure minima
are attained. The proof combines the support and curvature representation
for nonsmooth bodies, exact enclosure calculations for the heptagon, Fourier
estimates for competitors, and quantitative local rigidity.

## Statements and proof

- [Written proof](docs/full-draft-proof.md)
- [Research map](docs/RESEARCH.md)
- [Geometry and exact formal statements](docs/STATEMENT_FIDELITY.md)
- [Prior work](docs/PRIOR_WORK.md)
- [Provenance](docs/PROVENANCE.md)

The Lean entry points are [the right-triangle bound](Linderholm/SharpRight.lean),
[the isosceles-right bound](Linderholm/SharpIsosceles.lean), and
[their joint statement](Linderholm/SharpConstantWidth.lean).
The [verification status](FORMALIZATION_STATUS.md) records the local checks
for these proof sources.

## Prior work

Thäle's paper states the constant-width factor $2.07016\ldots$.
Seamons's preprint gives polygonal counterexamples to the factor-two
conjecture over arbitrary convex bodies. The sharp bounds in this project
concern the constant-width subclass. Bald's Lean development treats
Barbier's theorem for a Reuleaux triangle and the convex four-vertex
theorem. The [literature review](docs/PRIOR_WORK.md) gives the earlier
special cases, geometric and analytic background, exact polygonal
comparisons, and the search scope. [Thäle](https://doi.org/10.1007/s00022-025-00783-4),
[Seamons](https://doi.org/10.5281/zenodo.24095174), [Bald](https://github.com/jpbald93/barbier)

## Palomar package

[Challenge.lean](Challenge.lean) states the compared results using Mathlib.
[Solution.lean](Solution.lean) supplies their proofs from the project library.
[Definitions.lean](Linderholm/Definitions.lean) and the Challenge use the same
ordered declaration block for the types and scalar expressions in those statements.
[comparator.json](comparator.json) lists the declarations and permitted
axioms, and [formalization.yaml](formalization.yaml) records their alignment
with the written argument. The deliberate proof placeholders belong to
the standalone Challenge.

Run these commands from the repository root with the pinned Lean toolchain.

~~~sh
lake exe cache get
lake build
lake env lake comparator --config=comparator.json
~~~
