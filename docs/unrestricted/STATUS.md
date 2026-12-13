# Unrestricted research and formalization status

## Mathematical claims

| Result | Evidence and scope |
| --- | --- |
| Original factor-two conjecture is false | Seamons's credited November 2026 preprint; primary paper read and exact certificate checked |
| Every body has R(K)≤10000/4497<2.224 | Complete adaptive quadrilateral/mixed-area argument and full-range cap estimates; uses Mögling's classical quadrilateral theorem, explicitly credited |
| Every body has R(K)<9/4; the attained supremum also obeys C_*<9/4 | Complete single-cap square-factor proof, paired fourth-power identity, equality classification, and an explicit better triangle for every equality rhombus; strict supremum uses the earlier attainment theorem |
| The diameter-frame enclosure constant is exactly 9/4 | Universal construction and an explicit square for which both diameter frames attain 9/4 |
| Every planar convex body has R(K)≤12/5 | Complete diameter normalization, three-point cap proof, and four-region scalar hand proof; no symmetry or boundary restriction |
| Continuum body has m(K)=2M and R(K)>2.02648738 | Complete all-orientation hand proof, convex joins, exact area expression, and displayed rational area bounds |
| New P64 has 2.0264864<R(P64)<2.0264865 | Complete written proof, 64 integer vertices, 311 exact concave-quadratic rows, uniform positive gap, and explicit upper triangle |
| Explicit analytic positively curved counterexample with R>2.02 | Complete sum-of-exponentials construction and homothetic sandwich proof |
| Same global supremum over analytic positively curved bodies | Hausdorff continuity, polygon density, and smoothing argument |
| Finite exact minimum for any rational polygon | Flush-side theorem and rational/quartic candidates, proved in the written note |
| Quartic/parabolic active-envelope identities | Exact algebra and local branch/coverage arguments |
| Prescribed-side product and thin-body estimate | Complete written proofs of T₋T₊≤4A² and R≤2(1+4ε²) for ε≤1/2 |
| Unrestricted supremum is attained | Complete written proof excluding degeneration and applying Hausdorff compactness |
| Contact-hull theorem and smooth measure balance | Complete written necessary conditions; no symmetry reduction assumed |
| Continuum candidate uniquely maximizes R over every P₄⊆L⊆Q | Complete forced-envelope and area-change hand proof; includes asymmetric and smaller-triangle-area competitors; anchors and five cage supports are fixed |
| Unique optimum over an explicit union of moving cages | Complete written first/second variation proof, algebraic isolation, and uniform transfer to every convex competitor in the stated class; no unrestricted reduction |
| Smooth local maximizers require intervals of active frames | Complete contact-hull/regularity argument; analytic positive curvature forces all frames active; constant aspect then forces a disk, explicitly shown nonmaximal |
| A global maximizer has a flat face or an active triangle with leg aspect greater than 33/20 | Complete perimeter/isoperimetry consequence of the strict-convex curvature balance; neither alternative is excluded |
| An explicit asymmetric pentagon family has ratio below 11/5 for every allowed physical aspect | Three explicit Euclidean enclosures, complete parameter coverage, and printed polynomial sign bounds; no transfer to nearby arbitrary bodies |
| Nonsmooth curvature obstacle and strictly convex measure balance | Complete written necessary conditions, including bodies with corners; no sufficient/global optimality claim |
| Global finite-accuracy reductions | Explicit polygon and rational-grid error bounds; fixed-N algebraicity in principle; optimizations not executed |
| Exact unrestricted sharp constant and extremizers | Still undetermined in this work |

The lower constructions improve the specific published 32-gon. The continuum
body also improves the earlier 64-gon. The numerical value near
2.02648739024 is only a roof-family candidate. It is not a new disproof of Linderholm's original assertion.

The current proved bracket is **2.02648738 < C_* ≤ 10000/4497 < 2.224**. The upper bound
and lower construction do not match, so they do not determine the sharp constant.

## Lean source coverage

| Module | Supplied proof bodies |
| --- | --- |
| UnrestrictedCore | Point-product inequality for actual Lebesgue triangle area; arbitrary-orientation certificate transfer; unrestricted target definition; similarity-sandwich stability |
| UnrestrictedCharts | Two exact slope charts, reflection plus leg exchange, complete orientation coverage, and reflection closure of genuine convex hulls |
| UnrestrictedPentagonCertificates | Credited twelve-row certificate and reusable affine/concave-quadratic interpolation |
| UnrestrictedRefinedCertificates | Embedded 64 vertices and 311 individually proved rows; exact interval coverage, reflection, shoelace arithmetic, and upper-triangle coordinate data |
| UnrestrictedRefinedGeometry | Actual convex-hull edge witnesses; all containing right triangles obey the absolute area lower bound; an actual containing upper triangle with its Lebesgue area |
| UnrestrictedGeometryReduction | Aspect identity, quartic stationarity, sinusoidal contact identity, central quartic and outer parabola identities |
| UnrestrictedGeometrySmoothing | Actual exponential-sublevel inclusions, reflection, exact exponential estimate, Hessian quadratic-form positivity, and body-level sandwich transfer |
| UnrestrictedFlatAlgebra | Broken-line area identity, section-product inequality, right-cover factors, displacement estimates, and rational thin-body thresholds |
| UnrestrictedContinuumAlgebra | Rational parameters and residuals, all displayed orientation margins, three full concave-quadratic intervals, shoulder-root signs, and ratio/area-cap arithmetic |
| UnrestrictedCapAlgebra | Exact factors and denominators, all three uniform coefficient bounds over their full ranges, square-root and AM–GM estimates, all four scalar regions, and ratio arithmetic; uncompiled source |

The main new geometric endpoints are
`UnrestrictedRefinedGeometry.all_containing_right_triangles` and
`UnrestrictedRefinedGeometry.exists_actual_upper_triangle`.
The lower endpoint proves an absolute area bound involving the explicit
rational `certifiedProduct`; it does not replace polygon measure by a named
coordinate constant. The uniform product target is one unit above qA/2,
so the drafted bound has an explicit positive area gap of two.

## Explicit missing formal steps

1. Identify the finite polygon's shoelace value with the actual Lebesgue area
   of its convex hull, and package the final unrestricted ratio/counterexample
   theorem using a genuine `ConvexBody`.
2. Identify the smoothing potential's displayed quadratic form with its
   second derivative, then formalize the real-analytic boundary and positive
   curvature conclusions.
3. Formalize the complete polygon contact-cell reduction and the global
   Hausdorff/density consequences if those written results are selected for
   further formalization. Their supporting algebra is already drafted.
4. Formalize the continuum convex body and its area integral, and the prescribed-side, thin-body, attainment, contact, and global finite-approximation geometric theorems. Formalize the cap geometry, universal `9/4` bound and its equality analysis, the earlier `12/5` bound, fixed- and moving-cage optimality, the curvature obstacle, the adaptive quadrilateral bound below `2.224`, and the smooth-extremizer restrictions. The scalar modules do not assert those body-level conclusions.
5. Elaborate and compile the source, repair issues, run both configured
   comparators, inspect transitive axioms, and independently check the proof.

No claim that these tasks are complete is made by a theorem name, a scalar
certificate, or a source scan. The source has no intentional proof holes or
custom axioms in its proof modules. Six deliberate stubs are confined to the
new standalone Challenge; the earlier fourteen remain in the constant-width
Challenge.

## Package and verification

`UnrestrictedChallenge.lean` imports Mathlib only and copies the definitions
used in its six statements. `UnrestrictedSolution.lean` imports the new
aggregate and supplies matching proof bodies. The permitted comparator axioms
are `propext`, `Quot.sound`, and `Classical.choice`.

For the continuum construction, a separate exact rational replay checked every
printed endpoint margin, root bracket, curvature comparison, polynomial
coefficient bound, and the four displayed area summand bounds. Multiple AI
agents independently reviewed the hand arguments; no independent human
expert review is claimed.

During the earlier stage, exact rational replay reconstructed every coefficient
from the frozen vertices and row data, checked strict convexity, reflection,
shoelace arithmetic, both full chart partitions, and upper-triangle
containment. The source embeds the witnesses and uses ordinary `norm_num`,
`ring`, and inequality proofs; no external script is a proof premise.

**No Lean, Lake, compilation, build, Comparator, kernel replay, or CI was run.**
All Lean claims are source drafts. No registry submission, Palomar acceptance,
or independent human peer review is claimed.
