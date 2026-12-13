/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.ActualIsoscelesRigidity
public import Linderholm.SharpAssembly

/-!
# The unrestricted sharp isosceles-right-triangle theorem

Actual rotation removes the phase normalization, and actual similarity
removes the width normalization. Uncompiled source draft.
-/

@[expose] public section
noncomputable section

namespace Linderholm

theorem isosceles_widthOne_competitor_similar (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (hcomp : IsoscelesExtremal K isoscelesConstant) :
    SimilarToHeptagon K := by
  let S := RotationNormalization.similarity (RotationNormalization.alignmentAngle K)
  have hc : IsoscelesExtremal (RotationNormalization.alignedBody K) isoscelesConstant :=
    S.isoscelesExtremal_body hcomp
  have h := ActualIsoscelesRigidity.aligned_competitor_rigidity
    (RotationNormalization.alignedBody K) (RotationNormalization.aligned_width K hw)
    (RotationNormalization.aligned_seventh_real K hw) hc
  exact (S.similarToHeptagon_body_iff K).mp h

/-- Full uncompiled proof draft, including every positive-width convex body,
the exact best constant, and the complete equality classification. -/
theorem sharp_isosceles_theorem : SharpIsoscelesTheorem :=
  sharpIsosceles_of_widthOne_classification isosceles_widthOne_competitor_similar

end Linderholm
