# Formalization status: constant-width draft

**Complete uncompiled source draft of the full sharp constant-width theory.** All three main target declarations now have explicit proof bodies. No successful elaboration, compilation, kernel check, Comparator run, or CI result is claimed. The user explicitly requested source drafting without Lean/Lake execution.

## Main declarations

| Declaration | Module | Scope |
| --- | --- | --- |
| `Linderholm.sharp_right_theorem` | `Linderholm/SharpRight.lean` | Every positive constant-width body, exact optimal arbitrary-right factor, all equality cases |
| `Linderholm.sharp_isosceles_theorem` | `Linderholm/SharpIsosceles.lean` | Every positive constant-width body, exact optimal isosceles-right factor, all equality cases |
| `Linderholm.sharp_constant_width_theory` | `Linderholm/SharpConstantWidth.lean` | The unchanged joint geometric target, including the reference body's geometric facts |

The target in `Linderholm/Definitions.lean` retains its original mathematical definitions and quantifiers. Only explanatory comments were updated. It uses actual Euclidean bodies, Lebesgue area, nondegenerate containing triangles, and every positive constant width. The final theorem adds no response, energy, proximity, regularity, or finite-contact hypothesis.

## Proof chain now supplied

| Layer | Principal modules | What is derived |
| --- | --- | --- |
| Support and actual enclosures | SupportContinuity, SupportTriangles, SupportTightening, SupportExhaustion, EnclosureAttainment | Separation, all support halfplanes, actual containing triangles, exhaustive tightening, attained minima |
| Width and phase normalization | Similarity, RotationNormalization, SimilarityClassification | Actual body and triangle transformations, area scaling, Fourier phase alignment, equality transport |
| Nonsmooth geometry and area | ConstantWidthRegularity, CurvatureRepresentation, BodyGraphs, VerticalArea, SupportArea | C¹,¹ support, measurable curvature in the correct bounds, antipodality, actual Lebesgue area formulas |
| Complete Fourier theory | RealFourierTools, CurvatureParseval, FourierDeficit, SupportFourier | Full convergent series, Parseval, actual area deficit, elimination of irrelevant modes |
| Spectral constraints | OctagonalFourier, JointHarmonicIntegration, PositiveMoments, PositiveMomentIdentification, VisibleSupport, VisibleCoefficients, SpectralEnvelope | Actual-body projected energy, positive-measure Gram bounds, visible coefficients, infinite tails |
| Exact reference geometry | HeptagonSupport, HeptagonAreaIntegral, HeptagonRoot, HeptagonIsosceles, HeptagonRightMinimum | Explicit seven-disk body, width and area, unique aspect root, both exact attained enclosure optima |
| Actual response recovery | BlochGreen, BlochResidualIdentification, SevenPointConvolution, ActualRecovery | Full alias series, reflected interpolants, actual support convolution, four recovery bounds |
| Calibrated actual averages | MixedGreenRepresentation, DihedralSupportAverage, DihedralDefect, ActualActiveAverage, ActualIsoscelesAverage | Actual dihedral support/curvature, mixed Green representation, both triangle calibrations |
| Global right proximity | OuterRange, AspectDescent, AspectFourier, FiniteEnergyCutoff, MiddleSpectral, ActualNearMiddleExclusion, ActualFarExclusion, ActualTailExclusion, CompetitiveProximity | Every actual right competitor has aligned defect below 1/160 |
| Global isosceles proximity | IsoscelesProximityConstants, IsoscelesFirstExclusion, IsoscelesSecondExclusion, NearMomentAliases | Actual isosceles amplitude and aligned defect below 1/500, with the full mode-69 tail |
| Exact quadratic response | OddGreen, QuadraticTriangleResponse, HeptagonAmplitude | Complete multiplier trace and sharp triangle-response bound for arbitrary orientations |
| Actual local decomposition | PrimitiveRamp, SwitchPrimitive, SwitchMomentFold, ActualPrimitive, PrimitiveWeakDerivative, CurvaturePerturbationEnergy, PerturbationArea | Actual masses and primitives, exact moment folding, weak Fourier split, actual area variation |
| Mass and cross energies | SwitchMassFourier, SwitchMassPotential, SwitchMassEnergy, SwitchQuadrature, SwitchPotentialPairing | Finite Parseval, exact four-mode mass energy, global potential bounds, rigorous integrated series, actual cross-energy identity |
| Quantitative local rigidity | LocalMassResponse, LocalEnergyBounds, IsoscelesResponseConstants, IsoscelesLocalEnergy, LocalCompetitor, IsoscelesLocalCompetitor, LocalAbsorption | Both local energy majorants and actual competitor inequalities; all absorption inputs discharged |
| Zero defect and global assembly | ZeroDefectRigidity, MomentRigidity, ActualRightRigidity, ActualIsoscelesRigidity, SharpAssembly, SharpRight, SharpIsosceles, SharpConstantWidth | Zero moment identifies the heptagon; global localization and similarity give both unrestricted sharp statements |

The actual right local estimate is

`E ≤ (59/250) T sqrt(T) + (21/5) T² + 35 γT + 89 γ²`.

The actual isosceles local estimate is

`E ≤ (9/16) T sqrt(T) + 12 T² + 100 γT + 200 γ²`.

Here the energy, moment, and spread are constructed from the actual body. They are not independent inputs assumed by the main theorem. The exact cross-energy pairing accounts for the complete infinite Fourier tail.

## Challenge and Solution

The comparator selects fourteen matching declarations: the original four finite/scalar results; actual heptagon geometry; root existence/uniqueness; both geometric minimum-attainment statements; both exact heptagon enclosure optima; actual area bounds; and the three main declarations listed above.

Challenge imports only Mathlib. Its geometric definitions are copied verbatim from Definitions.lean. The fourteen deliberate Challenge stubs have matching explicit Solution proof bodies. Proof modules and Solution do not import Challenge. The comparator permits only `propext`, `Quot.sound`, and `Classical.choice`.

## Verification boundary and remaining work

The requested source-drafting scope is complete: the full target has a proof body, with no deliberately omitted mathematical premise or intentional proof hole in its supporting modules.

**Machine verification remains unperformed.** Required later work is to elaborate and compile the draft, repair any syntax/API/tactic issues revealed, run the configured comparator, inspect transitive axioms, and independently check the resulting proof. Those steps were not authorized in this task because the user explicitly prohibited builds and compilation. Their absence is not disguised by source counts or placeholder scans.

Performed during drafting: source inspection, independent agent review of critical identities and constants, exact rational arithmetic cross-checks, inspection of pinned Mathlib APIs, local import/dependency checks, definition/signature comparison, and comment/string-aware scans for forbidden constructs. The written manuscript remains in docs/full-draft-proof.md; the unrestricted Linderholm problem beyond constant width remains outside this result.

## Separate unrestricted extension

The separate unrestricted research PR adds an exact 64-gon obstruction,
explicit analytic smoothing, and a finite polygon reduction. Its Lean source
is **partial and uncompiled**, independently of the complete source coverage
claimed above for the constant-width target.

The new draft supplies all 311 certificate rows, complete angular coverage,
actual convex-hull edge witnesses, an absolute area lower bound for every
containing right triangle, and an actual upper triangle with its Lebesgue
area. The polygon's shoelace-to-Lebesgue-area identification and the analytic
boundary/curvature conclusions remain formalization obligations. See
[the unrestricted status record](docs/unrestricted/STATUS.md).

The new `UnrestrictedChallenge`/`UnrestrictedSolution` comparator selects six
matching supporting statements. Those statements do not assert a complete
formal unrestricted ratio theorem or an exact universal sharp constant. The
original geometric definitions, fourteen compared constant-width statements,
and no-build restriction remain unchanged.


### Unrestricted sharp-constant attack: additional written results

The continuation gives a continuum body with exact minimum `2M` and a proved
ratio above `2.02648738`. It proves that the unrestricted supremum is attained,
a quantitative thin-body estimate, necessary active-contact conditions, and
finite approximations of the global constant with explicit error. These are
written mathematical results. **The sharp unrestricted constant remains
undetermined.** The numerical roof-family candidate near `2.02648739024` is
not a proved universal bound.

`UnrestrictedFlatAlgebra` and `UnrestrictedContinuumAlgebra` add uncompiled
proof bodies for supporting scalar inequalities and exact rational checks.
They do not formalize the continuum body's area integral or the global
compactness and extremality theorems. The six selected unrestricted
Challenge/Solution statements are unchanged. All prior proof modules and the
constant-width geometric target are preserved; only the unrestricted
aggregate adds the two imports. No compiler, build, or CI was run.

### Universal upper bound: 13 December continuation

The new written proof establishes `R(K) ≤ 12/5` for **every** planar convex
body. A diameter-aligned rectangle, four corner-product triangles, and a
three-point cap lemma reduce it to the complete four-region scalar argument
in `docs/unrestricted/cap-inequality-audit.md`. The resulting proved bracket
is `2.02648738 < C_* ≤ 2.4`; the sharp constant remains undetermined.

`UnrestrictedCapAlgebra` supplies an additional uncompiled draft of supporting
scalar identities and inequalities. The geometric cap reduction and final
body-level upper bound remain written proofs. The six Challenge/Solution
statements are unchanged. No build, compilation, kernel replay, or CI was run.

The same continuation proves exact unique optimality of the continuum body
among every convex body between the explicit fixed trapezoid and pentagon,
including asymmetric competitors and those with a smaller minimum triangle
area. It also proves a nonsmooth curvature obstacle for every unrestricted
local maximizer and removes that obstacle for strictly convex maximizers.
These geometric and variational theorems remain written proofs. The fixed
class has not been shown to contain an unrestricted maximizer.

### Pen-and-paper continuation: sharp diameter-frame bound

The later written proof improves the universal bound to `R(K)<9/4` and,
using the prior attainment theorem, `C_*<9/4`. The constant `9/4` is sharp
when the legs must follow a diameter frame. The proof uses a single cap
inequality, exact square and fourth-power identities, and an equality
classification forcing a rhombus, whose better orientation is explicit.
It replaces the earlier four-region calculation at the mathematical level.

As requested, this continuation supplies the pen-and-paper argument first.
No Lean files were edited or added. The existing supporting cap module
still concerns the earlier `12/5` argument; it is not a formalization of the
new theorem. The sharp unrestricted constant remains undetermined.


### Adaptive bound and moving contacts: further written proofs

The latest hand proof gives `C_*≤10000/4497<2.224`. It combines the cap
argument with mixed-area comparison to an inscribed quadrilateral and
Mögling's classical quadrilateral enclosure theorem. Four negative
discriminants, ten endpoint inequalities, and the asymmetric scalar bound
are displayed in the manuscript. This theorem has no new Lean source.

Two further written results establish a unique optimum over an explicit
union of moving contact cages and restrictions on smooth local maximizers.
The former permits moving shoulders and asymmetric competitors within each
cage, but retains its area-level and contact restrictions. The latter does
not exclude every smooth extremizer. Neither determines the unrestricted
sharp constant. All existing Lean files, targets, comparators, and dependency
pins are unchanged. No build, compilation, kernel replay, or CI was run.

A further written consequence of the strict-convex curvature balance bounds
the enclosure ratio in terms of active-triangle leg aspects. At aspect
`33/20` the bound is below `2.025`, so a global maximizer must have a flat
face or an active triangle with larger aspect. This necessary condition
has no new Lean source and does not resolve either alternative.

The adaptive enclosure for a specified asymmetric pentagon family is also
a written proof only. It handles all stated physical aspects but does not
change the universal bound. An exact finite-difference area identity records
the unresolved global inequality needed to control arbitrary face motions;
the inequality itself is not asserted as proved.
