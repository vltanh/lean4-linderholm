# Formalization status

The library, standalone Challenge, and Solution build on the pinned Lean
and Mathlib release. The library-wide axiom audit checks the sharp
theorems, every compared theorem, and the supporting declarations against
`propext`, `Quot.sound`, and `Classical.choice`.
The sandboxed Comparator matches every configured declaration and replays
the Solution export with Nanoda and Lean's default kernel.

## Main declarations

| Declaration | Module | Scope |
| --- | --- | --- |
| `Linderholm.sharp_right_theorem` | `Linderholm/SharpRight.lean` | Every positive constant-width body, exact optimal arbitrary-right factor, all equality cases |
| `Linderholm.sharp_isosceles_theorem` | `Linderholm/SharpIsosceles.lean` | Every positive constant-width body, exact optimal isosceles-right factor, all equality cases |
| `Linderholm.sharp_constant_width_theory` | `Linderholm/SharpConstantWidth.lean` | Both sharp bounds and the reference body's geometric facts |

The geometric definitions use Euclidean bodies, Lebesgue area, nondegenerate
containing triangles, and every positive constant width.

## Proof modules

| Layer | Principal modules | What is derived |
| --- | --- | --- |
| Support and actual enclosures | SupportContinuity, SupportTriangles, SupportTightening, SupportExhaustion, EnclosureAttainment | Separation, all support halfplanes, actual containing triangles, exhaustive tightening, attained minima |
| Width and phase normalization | Similarity, RotationNormalization, SimilarityClassification | Actual body and triangle transformations, area scaling, Fourier phase alignment, equality transport |
| Nonsmooth geometry and area | ConstantWidthRegularity, CurvatureRepresentation, BodyGraphs, VerticalArea, SupportArea | C¹,¹ support and bounded measurable curvature, antipodality, actual Lebesgue area formulas |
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
| Quantitative local rigidity | LocalMassResponse, LocalEnergyBounds, IsoscelesResponseConstants, IsoscelesLocalEnergy, LocalCompetitor, IsoscelesLocalCompetitor, LocalAbsorption | Both local energy majorants and actual competitor inequalities; absorption of the error terms |
| Zero defect and global assembly | ZeroDefectRigidity, MomentRigidity, ActualRightRigidity, ActualIsoscelesRigidity, SharpAssembly, SharpRight, SharpIsosceles, SharpConstantWidth | Zero moment identifies the heptagon; global localization and similarity give both unrestricted sharp statements |

The actual right local estimate is

`E ≤ (59/250) T sqrt(T) + (21/5) T² + 35 γT + 89 γ²`.

The actual isosceles local estimate is

`E ≤ (9/16) T sqrt(T) + 12 T² + 100 γT + 200 γ²`.

The proof constructs the energy, moment, and spread from the body. The cross-energy pairing accounts for the infinite Fourier tail.

## Challenge and Solution

The Challenge uses Mathlib and states both sharp bounds, their joint
geometric target, minimum attainment, the exact reference optima, the
heptagon's width and area, the aspect root, and the area, projection and
scalar bounds. The shared declaration block lives in
[Definitions.lean](Linderholm/Definitions.lean) and the standalone
[Challenge](Palomar/Challenge.lean). The intended proof placeholders occur in the
Challenge. The [Comparator configuration](Palomar/comparator.json) permits the
standard axioms above and invokes Nanoda.
