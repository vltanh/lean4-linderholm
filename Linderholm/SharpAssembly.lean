/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SimilarityClassification

/-!
# From actual competitor rigidity to the unrestricted sharp statements

Similarity transports the heptagon's exact enclosing triangles. Width
normalization extends the extremal classification to all positive widths.
-/

@[expose] public section
noncomputable section

namespace Linderholm

theorem right_attainment_of_similarToHeptagon {K : ConvexBody} {z : ℝ}
    (hz : RootSpecification z) (hK : SimilarToHeptagon K) :
    ∃ T : RightTriangle, T.Contains K.carrier ∧ T.area = rightConstantAt z * K.area := by
  obtain ⟨r, hr, p, U, hcarrier⟩ := hK
  let S : BodySimilarity := ⟨r, hr, p, U⟩
  have he : K = S.body heptagonBody := ConvexBody.eq_of_carrier_eq hcarrier
  obtain ⟨T, hc, ha⟩ := (heptagon_right_exact hz).2
  rw [he]
  refine ⟨S.triangle T, S.triangle_contains_image T hc, ?_⟩
  rw [S.triangle_area, S.body_area, ha]
  change S.scale ^ 2 * (rightConstantAt z * heptagonArea) =
    rightConstantAt z * (S.scale ^ 2 * planarArea reuleauxHeptagon)
  rw [reuleauxHeptagon_area]
  ring

theorem isosceles_attainment_of_similarToHeptagon {K : ConvexBody}
    (hK : SimilarToHeptagon K) :
    ∃ T : RightTriangle, T.Isosceles ∧ T.Contains K.carrier ∧
      T.area = isoscelesConstant * K.area := by
  obtain ⟨r, hr, p, U, hcarrier⟩ := hK
  let S : BodySimilarity := ⟨r, hr, p, U⟩
  have he : K = S.body heptagonBody := ConvexBody.eq_of_carrier_eq hcarrier
  obtain ⟨T, hi, hc, ha⟩ := heptagon_isosceles_exact.2
  rw [he]
  refine ⟨S.triangle T, (S.triangle_isosceles_iff T).2 hi,
    S.triangle_contains_image T hc, ?_⟩
  rw [S.triangle_area, S.body_area, ha]
  change S.scale ^ 2 * (isoscelesConstant * heptagonArea) =
    isoscelesConstant * (S.scale ^ 2 * planarArea reuleauxHeptagon)
  rw [reuleauxHeptagon_area]
  ring

theorem right_classification_of_widthOne {c : ℝ}
    (hclass : ∀ K : ConvexBody, HasConstantWidth K.carrier 1 →
      RightExtremal K c → SimilarToHeptagon K) :
    ∀ K : ConvexBody, PositiveConstantWidth K → RightExtremal K c → SimilarToHeptagon K := by
  intro K hK hc
  obtain ⟨w, hw, hwidth⟩ := hK
  let S := widthNormalization w hw
  have h := hclass (S.body K) (normalizedBody_widthOne K hw hwidth) (S.rightExtremal_body hc)
  exact (S.similarToHeptagon_body_iff K).mp h

theorem isosceles_classification_of_widthOne {c : ℝ}
    (hclass : ∀ K : ConvexBody, HasConstantWidth K.carrier 1 →
      IsoscelesExtremal K c → SimilarToHeptagon K) :
    ∀ K : ConvexBody, PositiveConstantWidth K → IsoscelesExtremal K c → SimilarToHeptagon K := by
  intro K hK hc
  obtain ⟨w, hw, hwidth⟩ := hK
  let S := widthNormalization w hw
  have h := hclass (S.body K) (normalizedBody_widthOne K hw hwidth) (S.isoscelesExtremal_body hc)
  exact (S.similarToHeptagon_body_iff K).mp h

theorem universalRight_of_classification {z : ℝ} (hz : RootSpecification z)
    (hclass : ∀ K : ConvexBody, PositiveConstantWidth K →
      RightExtremal K (rightConstantAt z) → SimilarToHeptagon K) :
    UniversalRightBound (rightConstantAt z) := by
  classical
  intro K hK
  by_cases hc : RightExtremal K (rightConstantAt z)
  · obtain ⟨T, hT, ha⟩ := right_attainment_of_similarToHeptagon hz (hclass K hK hc)
    exact ⟨T, hT, ha.le⟩
  · unfold RightExtremal at hc
    push_neg at hc
    obtain ⟨T, hT, ha⟩ := hc
    exact ⟨T, hT, ha.le⟩

theorem universalIsosceles_of_classification
    (hclass : ∀ K : ConvexBody, PositiveConstantWidth K →
      IsoscelesExtremal K isoscelesConstant → SimilarToHeptagon K) :
    UniversalIsoscelesBound isoscelesConstant := by
  classical
  intro K hK
  by_cases hc : IsoscelesExtremal K isoscelesConstant
  · obtain ⟨T, hi, hT, ha⟩ := isosceles_attainment_of_similarToHeptagon (hclass K hK hc)
    exact ⟨T, hi, hT, ha.le⟩
  · unfold IsoscelesExtremal at hc
    push_neg at hc
    obtain ⟨T, hi, hT, ha⟩ := hc
    exact ⟨T, hi, hT, ha.le⟩

theorem sharpRight_of_widthOne_classification
    (hclass : ∀ K : ConvexBody, HasConstantWidth K.carrier 1 →
      ∀ z : ℝ, RootSpecification z → RightExtremal K (rightConstantAt z) → SimilarToHeptagon K) :
    SharpRightTheorem := by
  obtain ⟨z, hz, hu⟩ := existsUnique_rootSpecification
  have hall := right_classification_of_widthOne (fun K hw => hclass K hw z hz)
  refine ⟨z, hz, hu, universalRight_of_classification hz hall, rightConstantAt_best hz, ?_⟩
  intro K hK
  exact ⟨hall K hK, rightExtremal_of_similarToHeptagon hz⟩

theorem sharpIsosceles_of_widthOne_classification
    (hclass : ∀ K : ConvexBody, HasConstantWidth K.carrier 1 →
      IsoscelesExtremal K isoscelesConstant → SimilarToHeptagon K) :
    SharpIsoscelesTheorem := by
  have hall := isosceles_classification_of_widthOne hclass
  refine ⟨universalIsosceles_of_classification hall, isoscelesConstant_best, ?_⟩
  intro K hK
  exact ⟨hall K hK, isoscelesExtremal_of_similarToHeptagon⟩

end Linderholm
