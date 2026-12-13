# Research map

## Main mathematical claims

The manuscript and hand-proof companion claim the following for every planar
convex body of positive constant width, without symmetry or regularity
assumptions:

| Enclosure class | Sharp area ratio | Claimed equality bodies |
| --- | --- | --- |
| Arbitrary right triangles | 1.87596216939762040335… | Regular Reuleaux heptagons, up to similarity |
| Isosceles right triangles | 1.8841974735258338… | Regular Reuleaux heptagons, up to similarity |

The exact constants are defined by trigonometric expressions and, for the
arbitrary-right result, an explicitly isolated stationarity root. The decimals
are illustrations, not proof premises.

The unrestricted Linderholm question ranges over arbitrary planar convex
bodies. This project addresses its entire constant-width subclass. It does
not claim the unrestricted conjecture.

**Subsequent literature correction and separate extension:** the original
unrestricted factor-two assertion has an exact pentagonal counterexample in
Seamons's 10 November 2026 preprint, DOI 10.5281/zenodo.24095174. The separate
[unrestricted research](unrestricted/README.md) credits that result, improves
its specific stronger 32-gon with a new 64-gon, and studies the still
undetermined best universal constant. This does not alter the constant-width
targets in the retained manuscript.

## Reading order

1. **[The full standalone proof](full-draft-proof.md)** is the current written
   proof. It includes all analytic prerequisites, complete seven-disk and
   heptagon contact calculations, the global hand-proof replacement and explicit
   rational arithmetic appendices. Start here.
2. [The retained manuscript](archive/manuscript-v3.md) contains the support
   representation, Fourier inequalities, exact heptagon calculation, symmetry
   results, isosceles completion, and local rigidity proofs.
3. [The hand-proof companion](hand-proof.md) replaces the global 190-box
   certificate and residual meshes. Its formulas and finite arithmetic tables
   are the current proof route for the arbitrary-right global completion.
4. [Formalization status](../FORMALIZATION_STATUS.md) distinguishes the actual
   Lean proof terms from the unproved geometric and analytic bridges.
5. [Statement fidelity](STATEMENT_FIDELITY.md) explains the exact formal
   geometric target.

The retained manuscript is preserved verbatim at its pre-hand-proof version,
including historical references to computational scripts. Those references
describe the earlier route; they are not dependencies of the replacement
argument. The current repository does not depend on or invoke those scripts.

## Hand-proof mechanism

After normalizing width to one, set ε = 2/π − |r₇|, where r₇ is the seventh
curvature Fourier coefficient.

| Range | Argument | Finite comparisons |
| --- | --- | --- |
| ε ≤ 1/160 | Analytic full-body local rigidity | Retained analytic proof |
| 1/160 ≤ ε ≤ 1/20 | Parseval cutoff 37, separate convexity | 6 |
| 1/20 ≤ ε ≤ 3/40 | Parseval cutoff 21, separate convexity | 6 |
| 3/40 ≤ ε ≤ 1/6 | Balance the two triangle families; four convex polygons | 10 |
| 1/6 ≤ ε ≤ 2/5 | A convex quartic | 2 |
| ε ≥ 2/5 | Analytic aspect descent | Retained analytic proof |

Sixteen positive-polynomial expansions establish the four recovery
inequalities on their natural pieces. The finite layer has 232 normalized
Bernstein coefficients. The analytic Fourier-tail estimates control omitted
frequencies; truncation is not a finite-support assumption.

The new global comparisons are strict. Equality is therefore reduced to
the existing local rigidity theorem, and the exact heptagon calculation
supplies attainment.

## Earlier and structural results retained

The manuscript also records the earlier universal estimates, the exact
heptagon obstruction, global dihedral-symmetry extremality, strict local
extremality among irregular Reuleaux heptagons, spectral proximity for the
isosceles problem, primitive-energy inequalities, positive-moment constraints,
and an elementary perimeter-based enclosure estimate.

The source's finite-contact reduction has an explicit finiteness hypothesis;
it is not used to conclude the main unrestricted constant-width claims.
The octagon-rotor minimum cited from Bayen is existing literature, not a new
result of this project.

## Literature and priority

The retained manuscript includes the source audit and full bibliography.
The contemporary published comparison used there is Christoph Thäle,
*A note on a problem posed by Linderholm*, Journal of Geometry 117, article 1
(2026), DOI [10.1007/s00022-025-00783-4](https://doi.org/10.1007/s00022-025-00783-4).
Its stated constant-width bound is 2.07016….

Other cited sources include Groemer (constant-width stability), Kuperberg
(circumscription), Falco–Myroshnychenko (area minimization with symmetry),
and Bayen (rotor minimization). See the original bibliography for exact
relationships and identifiers.

This PR preserves the research audit; it does not assert that a fresh search
has established priority. The mathematical proof has not received external
expert review. The Lean draft is not a substitute for that review.
