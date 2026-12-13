/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CurvatureRepresentation
public import Linderholm.Similarity

/-!
# Recovering the actual body from curvature

Equality of curvature almost everywhere determines the body up to translation.
The conclusion refers to the original carriers, using their defining support
suprema and support-halfplane separation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Linderholm

/-- Angular support data determines support values in every vector direction. -/
theorem support_eq_of_angularSupport_eq (K J : ConvexBody)
    (h : ∀ t : ℝ, angularSupport K t = angularSupport J t) (u : Plane) :
    support K.carrier u = support J.carrier u := by
  by_cases hu : u = 0
  · simp [hu, support_zero]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), ne_of_gt hn]
  obtain ⟨t, ht⟩ := exists_normal_eq hunit
  have huform : u = ‖u‖ • normal t := by
    rw [ht, smul_smul, mul_inv_cancel₀ (ne_of_gt hn), one_smul]
  rw [huform, support_smul_nonneg K _ hn.le, support_smul_nonneg J _ hn.le]
  exact congrArg (fun q : ℝ => ‖u‖ * q) (h t)

theorem carrier_eq_of_angularSupport_eq (K J : ConvexBody)
    (h : ∀ t : ℝ, angularSupport K t = angularSupport J t) :
    K.carrier = J.carrier :=
  carrier_eq_of_support_eq K J (support_eq_of_angularSupport_eq K J h)

/-- The genuine translation similarity, useful for curvature rigidity. -/
def translationSimilarity (v : Plane) : BodySimilarity where
  scale := 1
  scale_pos := by norm_num
  offset := v
  isometry := LinearIsometryEquiv.refl ℝ Plane

theorem translationSimilarity_apply (v x : Plane) :
    translationSimilarity v x = v + x := by
  simp [translationSimilarity, BodySimilarity.apply]

/-- Same measurable curvature implies equality of the original carriers
after one translation. No area or Fourier uniqueness assumption is used. -/
theorem carrier_eq_translation_of_curvature_eq_ae (K J : ConvexBody)
    {wK wJ : ℝ} (hK : HasConstantWidth K.carrier wK)
    (hJ : HasConstantWidth J.carrier wJ)
    (hρ : curvatureDensity K =ᵐ[volume] curvatureDensity J) :
    K.carrier =
      (fun x : Plane => (angularSupportPoint K 0 - angularSupportPoint J 0) + x) ''
        J.carrier := by
  let v := angularSupportPoint K 0 - angularSupportPoint J 0
  let S := translationSimilarity v
  have he : K.carrier = (S.body J).carrier := by
    apply carrier_eq_of_angularSupport_eq
    intro t
    rw [angularSupport_eq_of_curvature_eq_ae K J hK hJ hρ]
    unfold angularSupport
    rw [S.support_body]
    change support J.carrier (normal t) + inner ℝ v (normal t) =
      inner ℝ v (normal t) + 1 * support J.carrier (normal t)
    rw [one_mul, add_comm]
  simpa only [BodySimilarity.body_carrier, S, translationSimilarity_apply, v] using he

theorem similar_of_curvature_eq_ae (K J : ConvexBody)
    {wK wJ : ℝ} (hK : HasConstantWidth K.carrier wK)
    (hJ : HasConstantWidth J.carrier wJ)
    (hρ : curvatureDensity K =ᵐ[volume] curvatureDensity J) :
    SimilarSets J.carrier K.carrier := by
  refine ⟨1, by norm_num, angularSupportPoint K 0 - angularSupportPoint J 0,
    LinearIsometryEquiv.refl ℝ Plane, ?_⟩
  simpa using carrier_eq_translation_of_curvature_eq_ae K J hK hJ hρ

end Linderholm
