/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.IsoscelesLocalEnergy
public import Linderholm.IsoscelesLocalCompetitor
public import Linderholm.LocalAbsorption
public import Linderholm.MomentRigidity

/-!
# Actual arbitrary-body isosceles rigidity

Global spectral proximity supplies the local moment and spread bounds.
The actual Green calibration and full energy estimate force zero moment.
The proved curvature rigidity then identifies the actual convex body.
Only the harmless seventh-phase normalization is exposed in the final
interface; similarity normalization is handled by the geometric wrapper.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

namespace Linderholm.ActualIsoscelesRigidity

open SwitchPrimitive DihedralAverage CurvaturePerturbationEnergy

theorem local_parameters_of_proximity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hG : isoscelesAmplitude K ≤ 1 / 500) (he : ActualRecovery.seventhDefect K ≤ 1 / 500) :
    localMoment K ≤ (1 / 700 : ℝ) ∧ isoSpread K ≤ (3 / 5000 : ℝ) := by
  have hT := localMoment_le_defect K hw
  have hprod := mul_le_mul_of_nonneg_left he (show 0 ≤ Real.pi ^ 2 / 14 by positivity)
  have hπ : Real.pi ^ 2 ≤ (10 : ℝ) := by
    have hπu : Real.pi ≤ (22 / 7 : ℝ) := by linarith [Real.pi_lt_d6]
    have hsq := Analytic.square_monotone Real.pi_pos.le hπu
    nlinarith
  have he0 := ActualRecovery.seventhDefect_nonneg K hw
  have hcal := isoSpread_le K hw
  have hslope := mul_le_mul IsoscelesProximity.calibration_constant_upper he he0
    (by norm_num [IsoscelesProximity.kappaHi] : 0 ≤ IsoscelesProximity.kappaHi)
  have hg7 := IsoscelesProximity.heptagon_oscillation_bounds.1
  have hscalar : (1 / 500 : ℝ) - IsoscelesProximity.gLo +
      IsoscelesProximity.kappaHi * (1 / 500) ≤ 3 / 5000 := by
    norm_num [IsoscelesProximity.gLo, IsoscelesProximity.kappaHi]
  constructor <;> nlinarith

theorem local_moment_zero (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : IsoscelesExtremal K isoscelesConstant)
    (hTu : localMoment K ≤ 1 / 700) (hgu : isoSpread K ≤ 3 / 5000) :
    localMoment K = 0 ∧ isoSpread K = 0 := by
  exact LocalAbsorption.isosceles_competitor_forces_zero
    (localMoment_nonneg K hw) hTu (isoSpread_nonneg K hw) hgu
    (IsoscelesLocalResponse.actual_energy_upper K hw hphase)
    (LocalCompetitor.isosceles_competitor K hw hcomp)

theorem local_rigidity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : IsoscelesExtremal K isoscelesConstant)
    (hTu : localMoment K ≤ 1 / 700) (hgu : isoSpread K ≤ 3 / 5000) :
    SimilarToHeptagon K := by
  exact SwitchPrimitive.similar_to_heptagon_of_localMoment_zero K hw
    (local_moment_zero K hw hphase hcomp hTu hgu).1

/-- No local energy, response, moment, spread, regularity, or finite-contact
hypothesis remains. The phase is obtained by an actual Euclidean rotation. -/
theorem aligned_competitor_rigidity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : IsoscelesExtremal K isoscelesConstant) : SimilarToHeptagon K := by
  have hG := IsoscelesProximity.preliminary_amplitude_lt K hw hcomp
  have he := IsoscelesProximity.aligned_defect_lt K hw hphase hcomp
  obtain ⟨hTu, hgu⟩ := local_parameters_of_proximity K hw hG.le he.le
  exact local_rigidity K hw hphase hcomp hTu hgu

end Linderholm.ActualIsoscelesRigidity
