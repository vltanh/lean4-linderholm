module

public import Linderholm.Geometry
public import Linderholm.SupportModel

@[expose] public section

noncomputable section

/-!
# Actual bodies and the antipodal support model

This module proves the width-identity bridge for an actual convex body's
support function. It does not assume the more substantial curvature, Fourier,
or triangle-area bridges.
-/

namespace Linderholm

/-- The support function of an actual body in the angular parametrization. -/
def angularSupport (K : ConvexBody) (t : ℝ) : ℝ :=
  support K.carrier (normal t)

theorem angularSupport_antipodal (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    angularSupport K t + angularSupport K (t + Real.pi) = w := by
  unfold angularSupport
  rw [normal_add_pi]
  exact hw (normal t) (normal_norm t)

/-- Normalizing the support values by the actual positive width. -/
def normalizedAngularSupport (K : ConvexBody) (w t : ℝ) : ℝ :=
  angularSupport K t / w

theorem normalizedAngularSupport_widthOne (K : ConvexBody) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w) :
    SupportModel.WidthOne (normalizedAngularSupport K w) := by
  intro t
  unfold normalizedAngularSupport
  rw [← add_div, angularSupport_antipodal K hw t]
  exact div_self (ne_of_gt hwpos)

/-- The model's antipodal leg identity is valid for each actual body. -/
theorem body_leg_antipodal (K : ConvexBody) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    SupportModel.leg (normalizedAngularSupport K w) (t + Real.pi) +
      SupportModel.leg (normalizedAngularSupport K w) t =
      2 * SupportModel.legMean :=
  SupportModel.leg_antipodal (normalizedAngularSupport_widthOne K hwpos hw) t

/-- A genuine supporting halfplane at every angular direction. -/
theorem body_supporting_halfplane (K : ConvexBody) (t : ℝ) :
    K.carrier ⊆ {x : Plane | inner ℝ x (normal t) ≤ angularSupport K t} :=
  body_subset_support_halfplane K (normal t)

/-- Each angular support value is attained at a point of the body. -/
theorem body_angularSupport_attained (K : ConvexBody) (t : ℝ) :
    ∃ x ∈ K.carrier, inner ℝ x (normal t) = angularSupport K t :=
  support_attained K (normal t)

/-- One member of a pair of actual body's normalized support numerators
lies below the universal mean. The geometric area interpretation is separate. -/
theorem body_one_numerator_le_mean (K : ConvexBody) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w) (t a : ℝ) :
    SupportModel.numerator (normalizedAngularSupport K w) t a ≤
        SupportModel.numeratorMean a ∨
      SupportModel.numerator (normalizedAngularSupport K w) (t + Real.pi) a ≤
        SupportModel.numeratorMean a :=
  SupportModel.one_of_pair_le_mean
    (normalizedAngularSupport_widthOne K hwpos hw) t a

end Linderholm
