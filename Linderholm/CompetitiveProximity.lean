/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.ActualNearMiddleExclusion
public import Linderholm.ActualTailExclusion
public import Linderholm.RotationNormalization

/-!
# Every actual competitive body is in the local rigidity range

Near, middle, farther, and tail exclusions cover the entire complement of
[0,1/160). Rotation preserves actual triangles and area, so the final
proximity statement imposes no phase or symmetry condition on the body.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

namespace Linderholm.CompetitiveProximity

theorem aligned_competitive_defect_lt (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : RightExtremal K (rightConstantAt z)) :
    ActualRecovery.seventhDefect K < (1 / 160 : ℝ) := by
  by_contra h
  have hlo : (1 / 160 : ℝ) ≤ ActualRecovery.seventhDefect K := le_of_not_gt h
  by_cases hnear : ActualRecovery.seventhDefect K ≤ 1 / 6
  · exact ActualExclusion.near_middle_contradiction K hw hz hphase hcomp ⟨hlo, hnear⟩
  · have hfarlo : (1 / 6 : ℝ) ≤ ActualRecovery.seventhDefect K := le_of_lt (lt_of_not_ge hnear)
    by_cases hfar : ActualRecovery.seventhDefect K ≤ 2 / 5
    · exact ActualFarExclusion.far_contradiction K hw hz hphase hcomp ⟨hfarlo, hfar⟩
    · exact ActualTailExclusion.tail_contradiction K hw hz hphase hcomp
        (le_of_lt (lt_of_not_ge hfar))

theorem aligned_competitor (K : ConvexBody) {c : ℝ} (hcomp : RightExtremal K c) :
    RightExtremal (RotationNormalization.alignedBody K) c := by
  intro T hT
  obtain ⟨U, hU, harea, _⟩ := RotationNormalization.pullback_triangle K T hT
  have h := hcomp U hU
  rw [RotationNormalization.aligned_area, ← harea]
  exact h

/-- Unconditional proximity for every actual width-one competitor.
The Fourier amplitude is measured before any normalization. -/
theorem competitive_defect_lt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) (hcomp : RightExtremal K (rightConstantAt z)) :
    2 / Real.pi - 2 * ‖curvatureComplexCoefficient K 1 7‖ < (1 / 160 : ℝ) := by
  have h := aligned_competitive_defect_lt (RotationNormalization.alignedBody K)
    (RotationNormalization.aligned_width K hw) hz
    (RotationNormalization.aligned_seventh_real K hw) (aligned_competitor K hcomp)
  simpa only [RotationNormalization.aligned_defect K hw] using h

end Linderholm.CompetitiveProximity
