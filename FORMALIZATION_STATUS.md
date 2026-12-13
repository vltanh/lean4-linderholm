# Formalization status

**Uncompiled source draft; the full sharp theorem is still not proved.**
Results described as drafted below have explicit Lean proof bodies. No
successful elaboration, kernel check, Comparator run, or CI result is claimed.
The user's instruction excludes all Lean/Lake execution.

## Exact target

`Linderholm.SharpConstantWidthTheory` in
[Linderholm/Definitions.lean](Linderholm/Definitions.lean) remains unchanged.
It uses actual Euclidean sets, Lebesgue area, nondegenerate containing
triangles, and every positive-width convex body. It includes both universal
sharp bounds, best-constant assertions, and full equality classifications.
There is no theorem asserting this proposition yet.

[docs/full-draft-proof.md](docs/full-draft-proof.md) contains the full
proposed written argument. Completion of that manuscript is distinct from
completion of its Lean translation.

## Actual geometric and analytic bridges now drafted

| Layer | Principal modules | Scope |
| --- | --- | --- |
| Support and separation | SupportContinuity | Lipschitz support, separating directions, body recovery from all support halfplanes |
| Similarity | Similarity | Actual body/triangle images, support and width scaling, Lebesgue-area scaling, extremality transport, reduction to width one |
| All enclosing triangles | TriangleCoordinates; SupportTightening; SupportExhaustion | Closed-halfplane membership, tightening, support-family cofinality for every actual triangle, both lower-bound equivalences |
| Attainment | EnclosureAttainment | Global minimizing actual triangles in both classes, from compactness |
| Exact arbitrary-body isosceles minimum | IsoscelesMinimum | Attained oscillation amplitude and exact minimum area `(beta-G)^2/2` |
| Nonsmooth regularity | ConstantWidthRegularity; CurvatureRepresentation | Unique support points, Lipschitz boundary map, C¹,¹ support, measurable curvature density in `[0,w]`, antipodal and first-moment identities |
| Actual body area | VerticalArea; BodyGraphs; SupportArea | Actual upper/lower graphs, Cavalieri area, Lipschitz substitution and integration by parts; support-curvature and support-energy area formulas |
| Infinite Fourier identities | CurvatureFourier; CurvatureParseval; RealFourierTools; FourierDeficit | Exact normalization, Parseval, elimination of mean/even/first modes, actual area deficit as the infinite weighted odd-mode sum |
| Infinite octagonal bound | OctagonalFourier | Haar projection and Parseval bound the full residue-class energy of every actual body |
| Joint seventh/ninth bound | JointHarmonicPolynomial; JointHarmonicIntegration | Positive algebraic majorant, exact moments through degree 14, integration and duality give the actual two-mode energy bound |
| Positive moments | PositiveMoments; PositiveMomentIdentification | L² Gram bound from the actual nonnegative curvature weight, exact low-mode identities, actual ninth-versus-fifth/third/eleventh constraint |
| Seventh phase and deficit | SeventhHarmonicBound | Exact amplitude bound, nonnegative deficit, explicit phase alignment |
| Spectral envelope | IntegerResidues; VisibleSupport; SpectralEnvelope | Infinite regrouping, actual isosceles-amplitude control, invisible tails, Cauchy–Schwarz area envelopes |
| Heptagon geometry | HeptagonSupport; HeptagonAreaIntegral | Seven-disk support, constant width one, actual area, and `heptagonGeometricFacts` |
| Aspect root | HeptagonRoot; HeptagonEnclosures | Existence, uniqueness, scalar profile minimum, rigorous trigonometric and tight root enclosures |
| Heptagon isosceles optimum | HeptagonIsoscelesScalar; HeptagonIsosceles | Global oscillation bound, attained peak, optimal actual isosceles enclosure, obstruction to every smaller universal factor |
| Exact arbitrary-right heptagon optimum | HeptagonSeventhApproximation; HeptagonAspectExclusion; HeptagonB1; HeptagonA; HarmonicCellMinima; HeptagonContactCells; HeptagonRightMinimum | Direct polynomial approximation, aspect strip, exhaustive closed contact cases, optimal actual right enclosure with attainment, and the obstruction to smaller factors |
| True residual constants | ResidualTrig; ResidualCoefficients | Actual transcendental component/knot boxes, exact trigonometric-polynomial identity, whole-cell residual inequality |
| Green alias series | BlochGreen | Explicit Green cell, endpoint matching, exact alias coefficients, convergence, reflection, termwise integration |
| Whole middle scalar domain | MiddleConstants; ConvexStrips; MiddleRange | All true constants, ten symbolic intersections and 17 incidences; six affine strips cover the entire balance-point trapezoid |
| Zero-defect rigidity | WeightedRigidity; CurvatureRigidity | Vanishing weighted nonnegative defect implies equal curvature a.e.; actual bodies then agree up to translation |

The earlier geometry, polynomial, near-range, farther-range, and scalar
absorption modules remain. These new bridges are not assumptions added to
the old `RangeEstimates` interface.

## What still blocks the full theorem

1. **Actual response recovery.** The residual inequalities and Green alias
   series are drafted. The reflected interpolant identification, support
   convolution, and four curvature-recovery inequalities must be assembled
   without additional analytic premises.
2. **Full-body local rigidity.** The final scalar absorptions and zero-defect
   geometric endpoint are drafted. Actual switch-mass/primitive decompositions,
   quantitative energy estimates, and both triangle calibrations must provide
   their hypotheses.
3. **Global analytic reductions.** The isosceles proximity argument, actual
   aspect descent, outer/tail exclusions, balance reduction away from the
   balance line, and all transfers to actual candidate bodies remain.
4. **Universal sharpness and equality.** Similarity and attainment are
   available, but all actual-body near/middle/far estimates are not yet
   discharged. The unconditional sharp declarations must follow after them.

These are mathematical formalization obligations, not merely possible build
errors. They are not custom axioms, opaque instances, or premises of a theorem
presented as the main result.

## Comparator scope

Challenge imports only Mathlib and includes a verbatim copy of the geometric
definitions. Eleven deliberate stubs match explicit Solution proofs:

1. Sharp finite octagonal projection bound.
2. Twelve near rational substitutions.
3. Whole-interval rational-center residual positivity.
4. Actual pi/sqrt-two farther quartic negativity.
5. Actual heptagon geometric facts.
6. Aspect-root existence and uniqueness.
7. Attained minimum among all enclosing right triangles.
8. Attained minimum among all enclosing isosceles right triangles.
9. Exact heptagon isosceles optimum, including attainment.
10. Geometric area bounds from the infinite Fourier formula.
11. Exact heptagon arbitrary-right optimum, including attainment.

This scope now includes substantial geometric results. It does not assert
the full sharp theorem. The comparator permits only `propext`,
`Classical.choice`, and `Quot.sound`. No transitive axiom audit was executed.

## Verification boundary

Performed: source inspection, exact rational cross-checks, inspection of
critical APIs at the pinned Mathlib revision, import/dependency checks,
definition/signature comparison, and comment/string-aware source scans.
No intentional proof holes or custom axioms occur in proof modules. The
only deliberate holes are the eleven standalone Challenge stubs.

Not performed: Lean/Lake execution, compilation, build, Comparator,
independent kernel replay, or CI. Source counts and the absence of holes
establish neither successful elaboration nor completion of omitted targets.
