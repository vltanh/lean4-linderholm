module

public meta import Lean.Elab.Command

import all Linderholm.ActualActiveAverage
import all Linderholm.ActualFarExclusion
import all Linderholm.ActualIsoscelesAverage
import all Linderholm.ActualIsoscelesRigidity
import all Linderholm.ActualNearMiddleExclusion
import all Linderholm.ActualPrimitive
import all Linderholm.ActualRecovery
import all Linderholm.ActualRightRigidity
import all Linderholm.ActualTailExclusion
import all Linderholm.AnalyticBounds
import all Linderholm.AspectBounds
import all Linderholm.AspectComparison
import all Linderholm.AspectCosineTest
import all Linderholm.AspectDescent
import all Linderholm.AspectFourier
import all Linderholm.AspectGeometry
import all Linderholm.BlochGreen
import all Linderholm.BlochResidualIdentification
import all Linderholm.BodyGraphs
import all Linderholm.BodySupport
import all Linderholm.CandidateDeficit
import all Linderholm.CircleRealTools
import all Linderholm.CoarseEnvelope
import all Linderholm.CompetitiveProximity
import all Linderholm.ConstantWidthRegularity
import all Linderholm.ConvexStrips
import all Linderholm.CurvatureFourier
import all Linderholm.CurvatureParseval
import all Linderholm.CurvaturePerturbationEnergy
import all Linderholm.CurvatureRepresentation
import all Linderholm.CurvatureRigidity
import all Linderholm.Definitions
import all Linderholm.DihedralDefect
import all Linderholm.DihedralSupportAverage
import all Linderholm.EnclosureAttainment
import all Linderholm.FarCertificates
import all Linderholm.FarScalars
import all Linderholm.FarSpectral
import all Linderholm.FiniteEnergyCutoff
import all Linderholm.FourierDeficit
import all Linderholm.FourierPrimitiveEnergy
import all Linderholm.Geometry
import all Linderholm.GlobalAssembly
import all Linderholm.HarmonicCellMinima
import all Linderholm.HeptagonA
import all Linderholm.HeptagonAmplitude
import all Linderholm.HeptagonAreaIntegral
import all Linderholm.HeptagonAspectExclusion
import all Linderholm.HeptagonB1
import all Linderholm.HeptagonCalibration
import all Linderholm.HeptagonCalibrationData
import all Linderholm.HeptagonContactCells
import all Linderholm.HeptagonEnclosures
import all Linderholm.HeptagonGreen
import all Linderholm.HeptagonIsosceles
import all Linderholm.HeptagonIsoscelesCalibration
import all Linderholm.HeptagonIsoscelesCalibrationData
import all Linderholm.HeptagonIsoscelesScalar
import all Linderholm.HeptagonRightMinimum
import all Linderholm.HeptagonRoot
import all Linderholm.HeptagonSeventhApproximation
import all Linderholm.HeptagonSupport
import all Linderholm.IntegerResidues
import all Linderholm.IsoscelesAliases
import all Linderholm.IsoscelesFirstExclusion
import all Linderholm.IsoscelesFourMode
import all Linderholm.IsoscelesLocalCompetitor
import all Linderholm.IsoscelesLocalEnergy
import all Linderholm.IsoscelesMinimum
import all Linderholm.IsoscelesPreliminary
import all Linderholm.IsoscelesProximityConstants
import all Linderholm.IsoscelesResponseConstants
import all Linderholm.IsoscelesSampleResponse
import all Linderholm.IsoscelesSecondExclusion
import all Linderholm.JointHarmonicIntegration
import all Linderholm.JointHarmonicPolynomial
import all Linderholm.LocalAbsorption
import all Linderholm.LocalCompetitor
import all Linderholm.LocalEnergyBounds
import all Linderholm.LocalMassBounds
import all Linderholm.LocalMassResponse
import all Linderholm.LocalResponseKernels
import all Linderholm.MiddleBalance
import all Linderholm.MiddleCertificates
import all Linderholm.MiddleConstants
import all Linderholm.MiddleRange
import all Linderholm.MiddleSpectral
import all Linderholm.MixedGreenRepresentation
import all Linderholm.MomentRigidity
import all Linderholm.NearCertificates
import all Linderholm.NearConstants
import all Linderholm.NearMomentAliases
import all Linderholm.OctagonalFourier
import all Linderholm.OctagonalProjection
import all Linderholm.OddGreen
import all Linderholm.OddGreenLipschitz
import all Linderholm.OuterRange
import all Linderholm.PerturbationArea
import all Linderholm.PolynomialPositivity
import all Linderholm.PositiveMomentIdentification
import all Linderholm.PositiveMoments
import all Linderholm.PrimitiveRamp
import all Linderholm.PrimitiveWeakDerivative
import all Linderholm.QuadraticTriangleResponse
import all Linderholm.RationalChecks
import all Linderholm.RealFourierTools
import all Linderholm.ResidualCoefficients
import all Linderholm.ResidualRecovery
import all Linderholm.ResidualTrig
import all Linderholm.RotationNormalization
import all Linderholm.SevenPointConvolution
import all Linderholm.SeventhHarmonicBound
import all Linderholm.SharpAssembly
import all Linderholm.SharpConstantWidth
import all Linderholm.SharpIsosceles
import all Linderholm.SharpRight
import all Linderholm.Similarity
import all Linderholm.SimilarityClassification
import all Linderholm.SpectralEnvelope
import all Linderholm.SupportArea
import all Linderholm.SupportContinuity
import all Linderholm.SupportExhaustion
import all Linderholm.SupportFourier
import all Linderholm.SupportModel
import all Linderholm.SupportTightening
import all Linderholm.SupportTriangles
import all Linderholm.SwitchMassEnergy
import all Linderholm.SwitchMassFourier
import all Linderholm.SwitchMassIdentities
import all Linderholm.SwitchMassPotential
import all Linderholm.SwitchMomentFold
import all Linderholm.SwitchPotentialBounds
import all Linderholm.SwitchPotentialPairing
import all Linderholm.SwitchPrimitive
import all Linderholm.SwitchQuadrature
import all Linderholm.TailScalars
import all Linderholm.TriangleArea
import all Linderholm.TriangleCoordinates
import all Linderholm.TrueResidualBounds
import all Linderholm.VerticalArea
import all Linderholm.VisibleCoefficients
import all Linderholm.VisibleSupport
import all Linderholm.WeightedRigidity
import all Linderholm.ZeroDefectRigidity
import all Linderholm
import all Palomar.Solution

open Lean Elab Command

/-- Check the transitive axioms of each library and Solution declaration. -/
elab "#audit" : command => do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Linderholm).isPrefixOf name || name == `Palomar.Solution then
      for declaration in data.constNames do
        let axioms ← liftCoreM <| collectAxioms declaration
        let forbidden := axioms.filter (!allowed.contains ·)
        unless forbidden.isEmpty do
          throwError m!"{declaration} uses axioms outside the permitted list: {forbidden}"
  logInfo "The library and Solution use only the permitted axioms."

#audit
