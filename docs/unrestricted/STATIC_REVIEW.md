# Unrestricted source review — 12 December 2026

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
