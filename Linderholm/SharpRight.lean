/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.ActualRightRigidity
public import Linderholm.SharpAssembly

/-!
# The unrestricted sharp right-triangle theorem

Actual rotation removes the phase normalization. Actual similarity removes
the width normalization. The resulting statement includes all positive-width
convex bodies, the exact best constant, and all equality cases.

Uncompiled source draft; no kernel verification is claimed.
-/

@[expose] public section
noncomputable section

namespace Linderholm

theorem right_widthOne_competitor_similar (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) {z : ℝ} (hz : RootSpecification z)
    (hcomp : RightExtremal K (rightConstantAt z)) : SimilarToHeptagon K := by
  have h := ActualRightRigidity.aligned_competitor_rigidity
    (RotationNormalization.alignedBody K) (RotationNormalization.aligned_width K hw) hz
    (RotationNormalization.aligned_seventh_real K hw) (CompetitiveProximity.aligned_competitor K hcomp)
  exact ((RotationNormalization.similarity (RotationNormalization.alignmentAngle K)).
    similarToHeptagon_body_iff K).mp h

/-- Full uncompiled proof draft: arbitrary acute aspect, unrestricted
positive constant width, sharp constant, and uniqueness up to similarity. -/
theorem sharp_right_theorem : SharpRightTheorem :=
  sharpRight_of_widthOne_classification (fun K hw _ hz hcomp =>
    right_widthOne_competitor_similar K hw hz hcomp)

end Linderholm
