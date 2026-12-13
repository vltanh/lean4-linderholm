# Sharp right-triangle enclosures of constant-width bodies, in Lean 4

[![Lean CI](https://github.com/vltanh/lean4-linderholm/actions/workflows/lean.yml/badge.svg)](https://github.com/vltanh/lean4-linderholm/actions/workflows/lean.yml)

How large an enclosing right triangle can a body of constant width
require? Every such planar body fits in a right triangle of area at
most $1.8759621694\ldots$ times its own area. If the legs must have
equal length, the sharp factor is $1.8841974735\ldots$. In either class,
the regular Reuleaux heptagon is the unique worst case up to similarity.
[Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX source and build instructions](docs/paper/README.md)

![Optimal right and isosceles right triangles enclosing the same blue Reuleaux heptagon at equal scale. Orange dots mark the support contacts.](docs/figures/optimal-enclosures.svg)

*The unrestricted minimum on the left has unequal legs. The equal-leg minimum on the right encloses the same body at a different orientation.*

## Definitions

A body is a compact convex subset of the Euclidean plane with nonempty
interior. Constant width means that the distance between the parallel
support lines is the same in every direction. The enclosure ratio is
the minimum Lebesgue area of a filled containing triangle in the
specified class, divided by the area of the body. Similarities allow
translation, rotation, reflection, and positive scaling.
[Definitions and statement correspondence](docs/definitions.md)

![A blue Reuleaux heptagon with its disk centers marked. The highlighted boundary arc has unit radius, and the parallel supports are one unit apart.](docs/figures/reuleaux-heptagon.svg)

*The reference body is the intersection of the unit disks centered at the marked vertices. The highlighted arc belongs to the disk centered at the rightmost vertex.*

## Results

| Result | Statement | Lean |
| --- | --- | --- |
| Right triangles | Sharp factor $1.87596216939762040335\ldots$, with equality exactly for bodies similar to the regular Reuleaux heptagon. The exact formula uses a unique root in $(111/100,113/100)$. | [SharpRight](Linderholm/SharpRight.lean) |
| Isosceles right triangles | Sharp factor $1.8841974735258338\ldots$, with the same equality bodies. The exact formula uses trigonometric values at rational multiples of $\pi$. | [SharpIsosceles](Linderholm/SharpIsosceles.lean) |
| Minimum attainment | Each enclosure class has a minimum for every body of positive constant width. | [EnclosureAttainment](Linderholm/EnclosureAttainment.lean) |
| Reference body | The intersection of the unit disks centered at the vertices of a regular heptagon of diameter one has width one and area $(\pi-7\tan(\pi/14))/2$. Its exact enclosing triangles attain the sharp factors. | [HeptagonEnclosures](Linderholm/HeptagonEnclosures.lean), [SharpConstantWidth](Linderholm/SharpConstantWidth.lean) |
| Supporting inequalities | Body-area bounds, an octagonal Fourier projection inequality, rational endpoint bounds, polynomial positivity for the middle range, and the farther-range quartic exclusion. | [Solution](Palomar/Solution.lean), [proof map](FORMALIZATION_STATUS.md) |

The [research map](docs/research.md) records the manuscript's additional
results on symmetry, proximity, and the energy of curvature perturbations.

## Proof outline

Supporting lines reduce the triangle minima to continuous functions of
orientation and aspect. An explicit calculation gives the heptagon's
area, minimizing orientations, and optimal aspect. A support and
curvature representation applies to the whole constant-width class,
including bodies with nonsmooth boundaries.

Fourier bounds control the area deficit. For isosceles triangles,
spectral proximity and quantitative local rigidity yield the sharp
bound. For arbitrary right triangles, local rigidity treats small
seventh-harmonic deficits, and finite Fourier cutoffs, convex
polynomial bounds, and aspect descent cover the other ranges.
[Proof map](FORMALIZATION_STATUS.md) · [Global exclusion calculations](docs/proof/hand-proof.md)

## Prior work

Thäle states a constant-width upper bound of $2.07016\ldots$. Seamons
gives a pentagon with exact minimum ratio $794766/392605$ and larger
certified ratios for a decagon and a $32$-gon, disproving Linderholm's
factor-two conjecture over arbitrary convex bodies. Bald and Tomar give
related Lean developments on support functions and Reuleaux polygons.
[Thäle](https://doi.org/10.1007/s00022-025-00783-4) · [Seamons](https://doi.org/10.5281/zenodo.24095174) · [Literature review](docs/prior-work.md)

## Palomar

The [Challenge](Palomar/Challenge.lean) states the targets using only
Mathlib. The [Solution](Palomar/Solution.lean) supplies proof terms from
the library. The [Comparator configuration](Palomar/comparator.json)
lists the compared statements and permitted axioms, and the
[metadata](Palomar/formalization.yaml) maps the statements to the manuscript.
The intentional proof placeholders are in the standalone Challenge.

## Layout

~~~text
Linderholm.lean   Lean library entry point
Linderholm/       Geometry, Fourier estimates, exact certificates, and sharp theorems
Palomar/          Challenge, Solution, Comparator, and metadata
docs/paper/       Manuscript and LaTeX sources
docs/figures/      Reuleaux heptagon and optimal enclosure diagrams
docs/proof/       Supporting mathematical proof
docs/archive/     Research snapshots
scripts/          Lean axiom audit and figure generation
~~~

## Verification

Run from the repository root.

~~~sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=Palomar/comparator.json
~~~

[Formalization status](FORMALIZATION_STATUS.md) · [Credits](docs/CREDITS.md) · [Apache-2.0 license](LICENSE)
