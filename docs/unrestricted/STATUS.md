# Unrestricted research and formalization status

## Mathematical claims

| Result | Evidence and scope |
| --- | --- |
| Original factor-two conjecture is false | Seamons's credited November 2026 preprint; primary paper read and exact certificate checked |
| New P64 has 2.0264864<R(P64)<2.0264865 | Complete written proof, 64 integer vertices, 311 exact concave-quadratic rows, uniform positive gap, and explicit upper triangle |
| Explicit analytic positively curved counterexample with R>2.02 | Complete sum-of-exponentials construction and homothetic sandwich proof |
| Same global supremum over analytic positively curved bodies | Hausdorff continuity, polygon density, and smoothing argument |
| Finite exact minimum for any rational polygon | Flush-side theorem and rational/quartic candidates, proved in the written note |
| Quartic/parabolic active-envelope identities | Exact algebra and local branch/coverage arguments |
| Exact unrestricted sharp constant and extremizers | Open in this work |

The new lower bound is a modest improvement over the specific published
32-gon. It is not a new disproof of Linderholm's original assertion.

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
4. Elaborate and compile the source, repair issues, run both configured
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

During development, exact rational replay reconstructed every coefficient
from the frozen vertices and row data, checked strict convexity, reflection,
shoelace arithmetic, both full chart partitions, and upper-triangle
containment. The source embeds the witnesses and uses ordinary `norm_num`,
`ring`, and inequality proofs; no external script is a proof premise.

**No Lean, Lake, compilation, build, Comparator, kernel replay, or CI was run.**
All Lean claims are source drafts. No registry submission, Palomar acceptance,
or independent human peer review is claimed.
