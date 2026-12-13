# Unrestricted source review — 13 December 2026

This record concerns source inspection and exact development arithmetic.
It is not an elaboration, kernel, or Comparator result.

## Exact mathematical replay

The frozen 64-gon certificate was replayed independently from its discovery
optimizer. The replay reconstructed affine coordinates and all quadratic
coefficients from vertices and rational edge parameters, rather than trusting
saved coefficients. It checked:

- 64 distinct vertices, 4,096 edge-halfplane inequalities, strict consecutive
  turns, and vertical reflection symmetry;
- exact shoelace value 3142575332998384317298978;
- 247 positive-chart and 64 negative-chart intervals covering [-1,1];
- all edge parameters, affine endpoint signs, negative quadratic leading
  coefficients, and strictly positive quadratic endpoint values;
- a uniform positive margin, comparison with the cited 32-gon upper bound,
  and containment in the explicit upper triangle.

The smallest quadratic endpoint margin is
10752307858731134617346379786731/335544320000000.
The new geometric upper-triangle ratio is below 2.0264865. A separate source
generation audit checked all 311 rows at the stronger product target M+1,
which is the target used in the Lean source.

## Source checks

The earlier stage added seven proof modules plus the aggregate, Challenge,
and Solution. This continuation adds two supporting algebra modules. These
source counts are not evidence of elaboration or mathematical completeness.

- All six selected Challenge/Solution theorem signatures match.
- Challenge imports Mathlib only and copies the required definitions.
- Local imports resolve and the import graph has no cycle.
- Comment/string-aware delimiter checks passed.
- No intentional proof holes, custom axioms, native decision procedures,
  unsafe declarations, or external checker premises were found in proof
  modules or Solution. The six new Challenge stubs are intentional.
- All prior Lean proof modules, Challenge/Solution files, and comparators are
  unchanged; the unrestricted aggregate adds two imports. The constant-width definitions,
  original Challenge/Solution and comparator, dependency pins, license,
  full written proof, and archived manuscript were preserved byte for byte.
- Metadata JSON/YAML and Lake TOML parse as data; no Lake command was invoked.

## Mathematical source review

The geometric review checked the point-product inequality, normalization,
reflection with leg exchange, edge-point membership, and explicit containing
triangle. A discovered missing interval-length factor in the generic concave
quadratic interpolation identity was corrected before publication. The
correct identity and the roof-envelope polynomial identities were checked
symbolically. The smoothing proof separately checks its exponential estimate,
set inclusions, Hessian positivity, and regularity argument.

The draft preserves the distinction between a coordinate shoelace value and
actual polygon Lebesgue area. The missing identification is documented in
STATUS.md and is not supplied as an assumption of a final ratio theorem.

**No Lean/Lake execution, build, compilation, Comparator, independent kernel
replay, transitive axiom audit, or CI was performed.** No external expert
review, Palomar acceptance, or registry submission is claimed.


## Continuum and global continuation

The exact `continuum_sharp.py --certify` replay was run independently after
the written proof was completed. It checks all printed rational endpoint
margins, the two algebraic root intervals, the displayed derivative bounds,
the central polynomial majorant's coefficient bounds, and each of the four
printed area-summand upper bounds. It uses rational arithmetic for these
checks, not an optimizer or a sampled angular grid. The full hand proof
explains why these finite calculations cover every orientation and establish
the actual convex body's area bound.

Separate AI agents reviewed the all-orientation proof, both tangent joins,
parabolic antiderivative, section-function product inequality, two-sign
right-triangle correction, thin-body threshold, attainment argument,
contact-hull cap shaving, smooth measure balance, and finite-accuracy
reductions. A proposed extension of the central arc to `|x|≤b` was rejected;
the final definition correctly restricts it to `|x|≤1`. No transcendence
claim is made about the remaining definite integral.

The search audit records a purported improvement from finitely many angular
constraints that failed unrestricted orientation validation. It is excluded
from all proved lower bounds. Asymmetric search failures are not treated as
an upper bound or as proof of symmetry.

The two new Lean modules contain explicit proof bodies for supporting
algebra only. Source review checked theorem truth, signs, plausible tactic
use, local imports, and forbidden constructs. Actual continuum geometry,
area integration, and the global structural theorems are not supplied by
those scalar declarations. The Challenge package was not expanded to imply
otherwise. No Lean, Lake, build, compilation, Comparator, kernel, or CI was run.

## Universal upper bound and fixed-contact continuation

The new geometric proof normalizes a diameter-aligned bounding rectangle,
constructs four actual containing right triangles, and bounds the body by
two concave caps. Its three-point cap argument was independently reviewed,
including the case where the peak lies to the right of both product
witnesses. That case correctly omits the right witness and compares the
resulting three-point polygon area with the middle-case expression.

The complete scalar argument proves `A≥5M/6` for `M≥3/5`; the elementary
area bound `A≥1/2` handles the complement. Three quadratic certificates,
their completed-square endpoint values, and all rational margins were
recomputed exactly. Region IV was simplified to a convex combination of
the two lower-cap estimates, followed by
`1−3c/5+c²/2−21/25=(2/5−c)(2/5−c/2)≥0`.
Together these give the unrestricted upper bound `12/5` without numerical
optimization, a fixed contact count, or an assumed symmetry.

The fixed-cage theorem received a separate geometric review of the two
support-functional forcing arguments, the smaller-triangle-area case,
uniform generator truncation, vertical derivative bounds, and tapered
convex-hull area comparison. The exact `--cage-audit` replay passes, but
the displayed hand argument supplies the theorem. The resulting class
keeps four anchors and five cage supports fixed; no reduction of an
unrestricted maximizer to that class is asserted.

The nonsmooth curvature theorem was reviewed through its separation
argument, dilation normalization, elementary moment duality, and the
strict-convexity argument removing the obstacle. It is a necessary
condition, not an optimality certificate.

The support-height search records asymmetric and corner-splitting trials,
including failed optimizer statuses. Its floating-point minima and dual
multipliers are not proof premises. It found no stronger lower witness.

`UnrestrictedCapAlgebra` is an additional **uncompiled** supporting source
draft. Its scope is scalar algebra and inequalities; it does not construct
the normalized body or its caps and does not assert a complete formal
`12/5` geometric theorem. The comparator's six selected unrestricted
statements and all earlier proof modules remain unchanged. No Lean/Lake
execution, build, compilation, Comparator, kernel replay, or CI was run.

The new module has 36 theorem declarations, including two private scalar
helpers. Static review checked the full parameter-range proofs, denominator
signs, square-root comparisons, weighted maximum, and plausible tactic/API
use. Comment/string-aware forbidden-construct and delimiter scans passed;
all local imports resolve without cycles. JSON/YAML/TOML metadata and the
research Python files parse as data/source. The original 14 and unrestricted
6 deliberate Challenge stubs remain the only intentional proof holes.
These checks do not establish Lean elaboration or kernel acceptance.

## Pen-and-paper 9/4 continuation

The new proof was independently read by the root and three research agents.
The review checked the three-point cap construction, the all-baseline
coefficient comparison, the exact square at the threshold, the final area
square, and the paired fourth-power identity. Each identity was also checked
symbolically; its sign and geometric use are justified in the written
argument, so no symbolic checker is a proof premise.

The equality audit distinguishes the normalized diamond from the original
rhombus after undoing unequal coordinate scalings. Both cap areas, the
threshold product, and centered peaks are forced. An explicit right triangle
of area `2A` then excludes unrestricted equality. The strict statement
`C_*<9/4` additionally invokes the earlier attainment theorem; it is not
inferred merely from pointwise strictness.

The frame-obstruction note was checked by exact radical arithmetic for all
projection widths, every edge-interior product, and the explicit tilted
triangle. That pentagon is explicitly shown to admit ratio below `2` and is
not presented as a new unrestricted lower witness.

No Lean files were edited or added for this continuation. No Lean/Lake,
build, compilation, Comparator, kernel replay, or CI was run.

## Adaptive directions, moving contacts, and smooth restrictions

The adaptive upper bound `C_*≤10000/4497<2.224` was independently read by
the root and a second research agent. The geometric review checked that
the parallel-support quadrilateral is bounded, that the mixed-area
identity holds even for redundant support constraints, and that the
right-triangle enclosure is constructed in the original Euclidean
coordinates. No claim that arbitrary affine maps preserve right angles
is used. Mögling's classical factor-two quadrilateral theorem is an
explicit input; its original proof is not reproduced here.

The root replayed all four discriminants, ten endpoint square-root bounds,
the asymmetric one-variable inequality, and the final rational comparisons
using exact fractions. The written proof supplies the identities and
inequalities themselves. The exhaustive cap-height cases and their
threshold overlaps were checked independently. The coefficient statement
at `M=0` is written in undivided form, avoiding an unnecessary division.

The moving-contact proof was reviewed for its first-derivative cancellation,
common-tangent second-variation identity, implicit flank derivatives, and
strict area convexity. The root also checked the displayed rational
antiderivative and flank derivative identities symbolically. The wider
interval `1.09≤b≤1.0921` received an independent geometric review: both
joins persist, the negative orientation chart is covered by an exact
reflected parabolic witness, and the fixed-cage comparison transfers with
truncation at `X=0.4`. The initial parabolic extension is shown redundant
by curvature; an earlier height comparison that fails over the wider
interval is not used. The curvature statement is explicitly restricted
to the portion needed before the shoulder contact. None of these checks
supplies a reduction of unrestricted maximizers to the moving-cage class.

The smooth-extremizer restrictions were independently reviewed by the root
and the adaptive-bound author. The review covered the nondegenerate contact
map, the image-of-nowhere-dense-set lemma, analytic continuation, Fourier
multipliers, and uniform localization of the optimizing aspect in the disk
perturbation. Constant aspect forces a disk in the stated regularity class,
and the explicit seventh harmonic improves the disk. Variable aspect remains
unresolved; the note does not exclude all analytic or strictly convex
maximizers.

Only manuscripts and research/status metadata changed. No Lean files were
added or edited, and no Lean/Lake execution, build, compilation, Comparator,
kernel replay, or CI was run. Exact and symbolic development checks are not
premises of the printed hand proofs or evidence of Lean verification.

The aspect condition received independent root and second-agent review.
The review checked the normalized triangle's area and perimeter, the
identification of its aspect with that of the actual containing triangle,
the direction of the isoperimetric inequality after substituting curvature
balance, monotonicity under reciprocal aspects, and the exact rational
comparison at `33/20`. Strict convexity is used precisely through the
earlier obstacle-free measure balance; no extra smoothness is assumed.

The adaptive pentagon enclosure received independent geometric review of
all three physical coordinate frames, perpendicularity, determinants,
supporting edges, containment inequalities, area formulas, monotonicity,
and exhaustive parameter coverage. Both the root and a second reviewer
independently replayed all eight endpoint polynomial identities and all
printed Taylor coefficient and tail bounds with exact arithmetic. The
finite rational sign argument is printed in full and uses no external
program as a premise. The result is limited to its explicitly defined
pentagon family and is not used to change the universal bound.

The finite-difference identity was checked directly by expanding the area
quadratic form and using obstacle complementarity. The single-face
rectangle example was independently verified from its four support values
and mixed area. The identified sufficient global inequality remains
unproved, and the example is not claimed to preserve minimum triangle area.
