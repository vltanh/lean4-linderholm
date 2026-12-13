/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.Geometry
public import Linderholm.SupportTriangles

/-!
# Lebesgue area of a genuine right triangle

This module derives the actual Lebesgue-area formula
from product measure, a one-dimensional integral, measure-preserving coordinate
equivalences, and the determinant change-of-variables theorem.

The base-times-height expression is proved equal to the area definition; it is
not assumed. No build, compiler, external numerical computation, or new axiom
is used.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Linderholm
namespace TriangleMeasure

/-- The same simplex with closed vertical fibres written explicitly. -/
theorem parameterSimplex_eq_closed_region :
    parameterSimplex =
      {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc 0 (1 - p.1)} := by
  ext p
  change (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1) ↔
    ((0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1 - p.1))
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, by linarith⟩, h₂, by linarith⟩
  · rintro ⟨⟨h₁, _⟩, h₂, h₃⟩
    exact ⟨h₁, h₂, by linarith⟩

/-- Open and closed vertical fibres have the same one-dimensional volume.
This proves equality of the two region volumes directly by Tonelli. -/
theorem parameterSimplex_volume_eq_open_region :
    volume parameterSimplex =
      volume (regionBetween (fun _ : ℝ => 0) (fun x : ℝ => 1 - x)
        (Icc (0 : ℝ) 1)) := by
  rw [parameterSimplex_eq_closed_region]
  change (volume : Measure ℝ).prod volume
      {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc 0 (1 - p.1)} =
    (volume : Measure ℝ).prod volume
      (regionBetween (fun _ : ℝ => 0) (fun x : ℝ => 1 - x) (Icc 0 1))
  have hclosed : MeasurableSet
      {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc 0 (1 - p.1)} :=
    measurableSet_region_between_cc measurable_const
      (measurable_const.sub measurable_id) measurableSet_Icc
  have hopen : MeasurableSet (regionBetween (fun _ : ℝ => 0) (fun x : ℝ => 1 - x)
      (Icc (0 : ℝ) 1)) := measurableSet_regionBetween measurable_const
    (measurable_const.sub measurable_id) measurableSet_Icc
  rw [Measure.prod_apply hclosed, Measure.prod_apply hopen]
  apply lintegral_congr
  intro x
  change volume {y : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc 0 (1 - x)} =
    volume {y : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Ioo 0 (1 - x)}
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · simp only [hx, true_and, setOf_mem_eq, Real.volume_Icc, Real.volume_Ioo]
  · simp only [hx, false_and, setOf_false, measure_empty]

theorem integral_affine_height :
    (∫ x in Icc (0 : ℝ) 1, (1 - x : ℝ)) = (1 / 2 : ℝ) := by
  calc
    (∫ x in Icc (0 : ℝ) 1, (1 - x : ℝ)) =
        ∫ x in (0 : ℝ)..1, (1 - x : ℝ) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        integral_Icc_eq_integral_Ioc]
    _ = (1 / 2 : ℝ) := by
      have hsub := intervalIntegral.integral_sub
        (μ := volume) (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
        (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1)
      rw [hsub, intervalIntegral.integral_const, _root_.integral_id]
      norm_num

/-- The reference simplex has actual product Lebesgue measure one half. -/
theorem parameterSimplex_volume :
    volume parameterSimplex = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [parameterSimplex_volume_eq_open_region]
  have h₀ : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Icc (0 : ℝ) 1) :=
    continuous_const.integrableOn_Icc
  have h₁ : IntegrableOn (fun x : ℝ => 1 - x) (Icc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).integrableOn_Icc
  have hle : ∀ x ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ 1 - x := by
    intro x hx
    linarith [hx.2]
  have hv := volume_regionBetween_eq_integral h₀ h₁ measurableSet_Icc hle
  change (volume : Measure ℝ).prod volume
      (regionBetween (fun _ : ℝ => 0) (fun x : ℝ => 1 - x) (Icc 0 1)) =
    ENNReal.ofReal (1 / 2 : ℝ)
  rw [hv]
  simpa only [Pi.sub_apply, sub_zero, integral_affine_height]

abbrev Coordinates := Fin 2 → ℝ

/-- The reference simplex in the function-space coordinates used by matrices. -/
def coordinateSimplex : Set Coordinates :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) ⁻¹' parameterSimplex

@[simp]
theorem mem_coordinateSimplex (x : Coordinates) :
    x ∈ coordinateSimplex ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  simp [coordinateSimplex, parameterSimplex, MeasurableEquiv.piFinTwo_apply]

theorem coordinateSimplex_volume :
    volume coordinateSimplex = ENNReal.ofReal (1 / 2 : ℝ) := by
  have h := (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).measure_preimage_equiv parameterSimplex
  change volume coordinateSimplex = volume parameterSimplex at h
  exact h.trans parameterSimplex_volume

/-- Translation preserves the volume of arbitrary sets; no image-measurability
assumption is needed because translation is a measurable equivalence. -/
theorem coordinate_translation_volume (v : Coordinates) (s : Set Coordinates) :
    volume ((fun x : Coordinates => v + x) '' s) = volume s := by
  have h := (measurePreserving_add_left (volume : Measure Coordinates) v).measure_preimage_emb (measurableEmbedding_addLeft v)
      ((fun x : Coordinates => v + x) '' s)
  have hset :
      (fun x : Coordinates => v + x) ⁻¹'
        ((fun x : Coordinates => v + x) '' s) = s := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have he : y = x := add_left_cancel hyx
      exact he ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [hset] at h
  exact h.symm

def legMatrix (T : RightTriangle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![T.leg₁ 0, T.leg₂ 0; T.leg₁ 1, T.leg₂ 1]

@[simp]
theorem legMatrix_apply (T : RightTriangle) (x : Coordinates) (i : Fin 2) :
    (Matrix.toLin' (legMatrix T) x) i =
      x 0 * T.leg₁ i + x 1 * T.leg₂ i := by
  fin_cases i <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      legMatrix, mul_comm]

theorem legMatrix_det (T : RightTriangle) :
    (legMatrix T).det =
      T.leg₁ 0 * T.leg₂ 1 - T.leg₂ 0 * T.leg₁ 1 := by
  simp [legMatrix, Matrix.det_fin_two]

/-- Orthogonality turns the determinant into the product of Euclidean leg
lengths, independently of orientation. -/
theorem legMatrix_abs_det (T : RightTriangle) :
    |(legMatrix T).det| = ‖T.leg₁‖ * ‖T.leg₂‖ := by
  have hdot : T.leg₁ 0 * T.leg₂ 0 + T.leg₁ 1 * T.leg₂ 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using T.orthogonal
  have h₁ : ‖T.leg₁‖ ^ 2 = T.leg₁ 0 ^ 2 + T.leg₁ 1 ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq T.leg₁
  have h₂ : ‖T.leg₂‖ ^ 2 = T.leg₂ 0 ^ 2 + T.leg₂ 1 ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq T.leg₂
  have hid :
      (legMatrix T).det ^ 2 +
        (T.leg₁ 0 * T.leg₂ 0 + T.leg₁ 1 * T.leg₂ 1) ^ 2 =
      ‖T.leg₁‖ ^ 2 * ‖T.leg₂‖ ^ 2 := by
    rw [legMatrix_det, h₁, h₂]
    ring
  have hsq : |(legMatrix T).det| ^ 2 = (‖T.leg₁‖ * ‖T.leg₂‖) ^ 2 := by
    simpa [hdot, sq_abs, mul_pow] using hid
  exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

def translatedCoordinateImage (T : RightTriangle) : Set Coordinates :=
  (fun x : Coordinates => WithLp.ofLp T.vertex + x) ''
    ((Matrix.toLin' (legMatrix T)) '' coordinateSimplex)

/-- The actual barycentric triangle is exactly the pullback of the translated
linear image of the reference simplex. -/
theorem carrier_eq_coordinate_preimage (T : RightTriangle) :
    T.carrier = WithLp.ofLp ⁻¹' translatedCoordinateImage T := by
  ext x
  constructor
  · rintro ⟨a, b, ha, hb, hab, hx⟩
    refine ⟨Matrix.toLin' (legMatrix T) ![a, b], ?_, ?_⟩
    · refine ⟨![a, b], ?_, rfl⟩
      simpa using (show 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 from ⟨ha, hb, hab⟩)
    · ext i
      fin_cases i <;> simp [legMatrix, hx, add_assoc, mul_comm]
  · rintro ⟨y, ⟨a, ha, rfl⟩, himage⟩
    obtain ⟨ha₀, ha₁, ha₂⟩ := (mem_coordinateSimplex a).mp ha
    refine ⟨a 0, a 1, ha₀, ha₁, ha₂, ?_⟩
    ext i
    have hi := congrArg (fun y : Coordinates => y i) himage
    fin_cases i <;>
      simpa [legMatrix, Matrix.vecHead, Matrix.vecTail, add_assoc, mul_comm] using hi.symm

/-- Actual Lebesgue volume of the triangle, before conversion to a real area. -/
theorem triangle_volume (T : RightTriangle) :
    volume T.carrier = ENNReal.ofReal (‖T.leg₁‖ * ‖T.leg₂‖ / 2) := by
  rw [carrier_eq_coordinate_preimage]
  have hp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv (translatedCoordinateImage T)
  change volume (WithLp.ofLp ⁻¹' translatedCoordinateImage T) =
    volume (translatedCoordinateImage T) at hp
  rw [hp]
  unfold translatedCoordinateImage
  rw [coordinate_translation_volume, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', coordinateSimplex_volume, legMatrix_abs_det]
  rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg T.leg₁) (norm_nonneg T.leg₂))]
  congr 1
  ring

end TriangleMeasure

/-- The actual Lebesgue area is half the product of the perpendicular legs. -/
theorem RightTriangle.area_eq_half_leg_product (T : RightTriangle) :
    T.area = ‖T.leg₁‖ * ‖T.leg₂‖ / 2 := by
  unfold RightTriangle.area planarArea
  rw [TriangleMeasure.triangle_volume]
  exact ENNReal.toReal_ofReal (by positivity)

theorem RightTriangle.area_pos (T : RightTriangle) : 0 < T.area := by
  rw [T.area_eq_half_leg_product]
  exact div_pos
    (mul_pos (norm_pos_iff.mpr T.leg₁_ne_zero) (norm_pos_iff.mpr T.leg₂_ne_zero))
    (by norm_num)

theorem RightTriangle.area_eq_half_leg_sq (T : RightTriangle) (h : T.Isosceles) :
    T.area = ‖T.leg₁‖ ^ 2 / 2 := by
  rw [T.area_eq_half_leg_product]
  change ‖T.leg₁‖ = ‖T.leg₂‖ at h
  rw [← h]
  ring

namespace SupportTriangles

/-- The supporting-family formula now describes actual Lebesgue area. -/
theorem triangle_area (K : ConvexBody) {w : ℝ} (hwpos : 0 < w)
    (hw : HasConstantWidth K.carrier w) (θ α : ℝ)
    (hc : 0 < Real.cos α) (hs : 0 < Real.sin α) :
    (triangle K hwpos hw θ α hc hs).area =
      numerator K θ α ^ 2 / Real.sin (2 * α) := by
  rw [RightTriangle.area_eq_half_leg_product]
  exact half_leg_product K hwpos hw θ α hc hs

end SupportTriangles
end Linderholm
