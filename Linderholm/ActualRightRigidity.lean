module

public import Linderholm.LocalEnergyBounds
public import Linderholm.LocalAbsorption
public import Linderholm.MomentRigidity
public import Linderholm.CompetitiveProximity

@[expose] public section

/-!
# Actual arbitrary-body right-triangle rigidity

The local energy and calibrated comparison are instantiated with the actual
curvature and actual triangle families. The coarse estimate forces the
small-spread condition. The sharp estimate then forces zero moment, and the
proved curvature rigidity identifies the body. Global spectral proximity
removes the local smallness condition for every phase-aligned competitor.

Uncompiled source draft.
-/

noncomputable section

namespace Linderholm.ActualRightRigidity

open SwitchPrimitive CurvaturePerturbationEnergy

theorem local_moment_zero (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : RightExtremal K (rightConstantAt z))
    (hTu : localMoment K ≤ 1 / 225) :
    localMoment K = 0 ∧ ActualRecovery.spread K z = 0 := by
  exact LocalAbsorption.right_competitor_forces_zero
    (localMoment_nonneg K hw) hTu (ActualRecovery.spread_nonneg K hw z)
    (LocalEnergy.competitive_spread_le_half K hw hz hcomp hTu)
    (HeptagonCalibration.lambda_lower hz).le
    (LocalEnergy.actual_energy_fine K hw hz hphase)
    (LocalCompetitor.right_competitor K hw hz hcomp)

theorem local_rigidity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : RightExtremal K (rightConstantAt z))
    (hTu : localMoment K ≤ 1 / 225) : SimilarToHeptagon K := by
  exact SwitchPrimitive.similar_to_heptagon_of_localMoment_zero K hw
    (local_moment_zero K hw hz hphase hcomp hTu).1

/-- Global aligned competitor rigidity: no moment, spread, symmetry,
regularity, or finite-contact hypothesis remains. -/
theorem aligned_competitor_rigidity (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : RightExtremal K (rightConstantAt z)) : SimilarToHeptagon K := by
  have he := CompetitiveProximity.aligned_competitive_defect_lt K hw hz hphase hcomp
  exact local_rigidity K hw hz hphase hcomp (localMoment_small K hw he.le)

end Linderholm.ActualRightRigidity
