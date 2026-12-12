# Formalization status

**Uncompiled, partial draft.** All descriptions of proof coverage below mean
that source-level proof terms have been supplied. No successful compilation,
kernel check, or Comparator run is claimed.

## Full written proof

[docs/full-draft-proof.md](docs/full-draft-proof.md) supplies the complete
proposed mathematical argument in one document: arbitrary-body normalization,
exact heptagon geometry, both rigidity arguments, every global range, explicit
arithmetic appendices, and final sharpness and equality. This written
completion does not establish completion of its Lean translation.

## Exact target

`Linderholm.SharpConstantWidthTheory` in `Linderholm/Definitions.lean`
contains the actual geometric theorem. It is a proposition definition, not
a theorem declaration.

It combines the concrete heptagon's geometric facts with both universal
sharp bounds, best-constant assertions and complete equality classifications.
The arbitrary-right statement includes root existence and uniqueness.
No finite-support, smoothness, symmetry, or finite-contact hypothesis is
inserted into the body class.

## Source supplied

| Layer | Source | Scope |
| --- | --- | --- |
| Ordinary geometry and exact constants | Definitions | Euclidean sets, actual Lebesgue area, genuine right triangles, explicit heptagon, exact target |
| Geometric infrastructure | Geometry | Positive body area, support attainment, supporting halfplanes, compact triangles, area monotonicity, genuine heptagon body |
| Actual comparison triangles | SupportTriangles; TriangleArea | Explicit perpendicular legs; width lower bound for the numerator; barycentric containment; actual Lebesgue triangle area and support-family area formula |
| Support algebra | SupportModel; BodySupport | Actual-body normalization; antipodal identities and attained oscillation minima |
| Aspect profile | AspectGeometry | Exact radical identities, positive denominators and area constant, rationalized profile, derivative equal to stationarity factor |
| Eight-point projection | OctagonalProjection | Sharp finite-dimensional energy inequality, attaining vertex, orbit mean-square identity |
| Scalar reductions | AnalyticBounds | Positive-moment tangent, caps, Parseval tail relaxation, balance reduction, convex combinations |
| Finite polynomial positivity | PolynomialPositivity; RationalChecks | Exact 12 near substitutions, all 232 rational Bernstein inequalities, polynomial identities, interval positivity, perturbation budgets |
| Full component-box residual positivity | TrueResidualBounds | All 232 true coefficient bounds recomputed over arbitrary real C,D in the full boxes; symbolic polynomial identities and whole-interval nonnegativity; no assumed coefficient-sign or perturbation premise |
| Near-range exclusion | NearCertificates | Entire near scalar domain under explicit constant enclosures; exact cap switches, separate convexity, high-spread secants, and sign-correct transfer |
| Middle-range arithmetic | MiddleCertificates | Sound rational interval arithmetic; actual scalar gaps at all 17 polygon/vertex incidences under the printed constant and coordinate boxes |
| Far-range exclusion | FarCertificates | Entire exact quartic negative for actual pi and sqrt(2), with rational majorization and convexity |
| Local scalar rigidity | LocalAbsorption | Both final energy absorptions, strictness, and zero-defect consequences under explicit energy/calibration estimates |
| Range logic | GlobalAssembly | Exact coverage and explicit conditional assembly |

The proof modules do not import the Challenge. The middle certificate proves
the actual branch formulas, not merely that ten supplied numbers are negative.
The constant and coordinate boxes on which that transfer relies remain
explicit hypotheses.

## Remaining obligations for the full theorem

1. **Curvature representation of every body.** From a genuine positive
   constant-width convex body, construct the width-normalized support
   function, prove its regularity, represent its curvature measure by a
   bounded density, and establish the antipodal and first-harmonic facts.
   The elementary angular width identity is already drafted in BodySupport.
2. **Exhaustive support parametrization and attainment.** SupportTriangles
   constructs genuine nondegenerate enclosing triangles for every acute support
   parameter and proves barycentric containment. TriangleArea derives their
   actual Lebesgue areas from product measure and the determinant image theorem.
   Prove support-halfplane equality, tightening of arbitrary enclosures, and
   compactness/continuity attainment for the complete optimizing family.
3. **Fourier and area identities.** Prove the coefficient definitions,
   Parseval identity, full infinite-tail estimates, and area-deficit formula
   for all admissible measurable curvature densities.
4. **Projected and positive-moment estimates.** Lift the finite octagonal
   estimate to the integral statement; establish the Gram/Toeplitz
   inequalities and all alias bounds from the actual density.
5. **Exact heptagon calculation.** Prove constant width one, identify its
   actual area with the exact formula, establish the isolated root's existence
   and uniqueness, and prove optimal enclosure formulas and attainment in
   both triangle classes. Positivity of the proposed constants and the
   exact profile derivative are already drafted in AspectGeometry.
6. **Analytic scalar enclosures.** Derive the high-precision heptagon and
   active-kernel constant boxes from their exact expressions. Coarse pi and
   sqrt-two enclosures used by the far quartic are already drafted.
7. **Analytic identification of the true residuals.** TrueResidualBounds
   now proves the polynomial inequality uniformly on the full C,D component
   boxes, preserving the exact central equalities. It assumes neither positive
   Bernstein coefficients nor a perturbation budget. Formalize the actual
   kernel's trigonometric-to-polynomial identity and derive its component boxes
   from the exact transcendental expressions.
8. **Near and middle geometric reductions.** Connect the scalar envelopes
   to actual candidates; prove polygon incidence/coverage and the actual
   coordinate boxes for all middle vertices. Negative proposed bounds alone
   are not treated as a proof of those boxes.
9. **Rigidity and tail exclusions.** Formalize the retained full-body local
   rigidity arguments for both triangle problems, the isosceles proximity
   argument and the far-harmonic exclusion. LocalAbsorption supplies both
   final scalar absorptions; the density/energy/calibration estimates that
   feed them and the zero-defect geometric classification are still needed.
10. **Final scale and equality assembly.** Instantiate the scalar range
    interface for all bodies, prove similarity invariance and establish
    universal existence, sharpness, and both directions of the equality
    classifications.

These are substantial mathematical formalization tasks, not merely build
errors. They are not installed as global axioms or hidden typeclass instances.

## Comparator scope

The standalone Challenge has only a canonical Mathlib import and complete
definitions for the four compared supporting results. The corresponding
Solution uses the proof modules. The exact geometric target is not replaced
by these weaker statements: it remains explicit and unproved.

The supplied comparator configuration permits only `propext`,
`Classical.choice`, and `Quot.sound`. No transitive axiom audit has been
executed. Deliberate Challenge stubs are expected by that architecture;
there are no intentional holes in the proof development.

A zero source count of proof placeholders does not mean that the omitted
geometric theorem has been proved.

## Verification performed and deferred

Performed: source review, exact-definition copying into the Challenge,
import/dependency inspection, forbidden-source-construct scan, arithmetic
cross-checks of finite formulas, and manifest consistency checks.

Deferred by the user's explicit instruction: all Lean/Lake execution,
builds, compilation, Comparator and independent-kernel replay, and CI.
No syntax, elaboration, performance, or kernel-success guarantee is made.
