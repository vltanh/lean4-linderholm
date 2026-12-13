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

The extension adds ten Lean files, including seven proof modules, with 5,439
physical source lines. These are descriptive counts, not evidence of
elaboration or mathematical completeness.

- All six selected Challenge/Solution theorem signatures match.
- Challenge imports Mathlib only and copies the required definitions.
- Local imports resolve and the import graph has no cycle.
- Comment/string-aware delimiter checks passed.
- No intentional proof holes, custom axioms, native decision procedures,
  unsafe declarations, or external checker premises were found in proof
  modules or Solution. The six new Challenge stubs are intentional.
- Every previous Lean file is unchanged. The constant-width definitions,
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
