/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.Similarity
public import Linderholm.CircleRealTools
public import Linderholm.ActualRecovery

/-!
# Phase alignment by an actual rotation of the body

A clockwise Euclidean rotation shifts the angular support in the opposite
direction and multiplies each curvature Fourier coefficient by a phase.
It preserves area, constant width, and containment.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory AddCircle
open scoped ComplexConjugate

namespace Linderholm.RotationNormalization

open RealFourier

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def rotatePoint (a : ℝ) (x : Plane) : Plane :=
  !₂[Real.cos a * x 0 + Real.sin a * x 1,
    -Real.sin a * x 0 + Real.cos a * x 1]

theorem rotatePoint_inverse (a : ℝ) (x : Plane) :
    rotatePoint (-a) (rotatePoint a x) = x := by
  have h₀ := congrArg (fun r : ℝ => x 0 * r) (Real.cos_sq_add_sin_sq a)
  have h₁ := congrArg (fun r : ℝ => x 1 * r) (Real.cos_sq_add_sin_sq a)
  ext i
  fin_cases i <;> simp [rotatePoint, Real.cos_neg, Real.sin_neg] <;>
    nlinarith

def rotationLinearEquiv (a : ℝ) : Plane ≃ₗ[ℝ] Plane where
  toFun := rotatePoint a
  invFun := rotatePoint (-a)
  left_inv := rotatePoint_inverse a
  right_inv := by
    intro x
    simpa only [neg_neg] using rotatePoint_inverse (-a) x
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [rotatePoint] <;> ring
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> simp [rotatePoint] <;> ring

theorem rotation_inner (a : ℝ) (x y : Plane) :
    inner ℝ (rotationLinearEquiv a x) (rotationLinearEquiv a y) = inner ℝ x y := by
  have h := congrArg (fun r : ℝ => (x 0 * y 0 + x 1 * y 1) * r)
    (Real.cos_sq_add_sin_sq a)
  simp [rotationLinearEquiv, rotatePoint, PiLp.inner_apply, Fin.sum_univ_two]
  nlinarith only [h]

def rotation (a : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  (rotationLinearEquiv a).isometryOfInner (rotation_inner a)

theorem rotation_symm_normal (a t : ℝ) : (rotation a).symm (normal t) = normal (t + a) := by
  change rotatePoint (-a) (normal t) = normal (t + a)
  ext i
  fin_cases i <;> simp [rotatePoint, normal, Real.cos_neg, Real.sin_neg,
    Real.cos_add, Real.sin_add] <;> ring

def similarity (a : ℝ) : BodySimilarity where
  scale := 1
  scale_pos := by norm_num
  offset := 0
  isometry := rotation a

def body (a : ℝ) (K : ConvexBody) : ConvexBody := (similarity a).body K

theorem body_width (a : ℝ) (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) : HasConstantWidth (body a K).carrier w := by
  simpa only [body, similarity, one_mul] using (similarity a).hasConstantWidth_body K hw

theorem body_area (a : ℝ) (K : ConvexBody) : (body a K).area = K.area := by
  simpa only [body, similarity, one_pow, one_mul] using (similarity a).body_area K

theorem angularSupport_body (a : ℝ) (K : ConvexBody) (t : ℝ) :
    angularSupport (body a K) t = angularSupport K (t + a) := by
  change support ((similarity a).body K).carrier (normal t) = _
  rw [(similarity a).support_body]
  simp only [similarity, inner_zero_left, one_mul, zero_add, rotation_symm_normal,
    angularSupport]

theorem centeredSupport_body (a : ℝ) (K : ConvexBody) (w t : ℝ) :
    centeredSupport (body a K) w t = centeredSupport K w (t + a) := by
  simp only [centeredSupport, angularSupport_body]

theorem circleSupport_body (a : ℝ) (K : ConvexBody) (x : OctagonalFourier.Circle) :
    SupportFourier.circleSupport (body a K) x =
      SupportFourier.circleSupport K (x + (a : OctagonalFourier.Circle)) := by
  obtain ⟨t, rfl⟩ := CircleRealTools.exists_real_representative x
  rw [← AddCircle.coe_add, SupportFourier.circleSupport_coe,
    SupportFourier.circleSupport_coe, centeredSupport_body]

theorem support_coefficient_body (a : ℝ) (K : ConvexBody) (n : ℤ) :
    complexCoefficient (centeredSupport (body a K) 1) n =
      fourier n (a : OctagonalFourier.Circle) * complexCoefficient (centeredSupport K 1) n := by
  rw [← SupportFourier.circleSupport_coefficient,
    ← SupportFourier.circleSupport_coefficient]
  have he : (SupportFourier.circleSupport (body a K) : OctagonalFourier.Circle → ℂ) =
      fun x => SupportFourier.circleSupport K (x + (a : OctagonalFourier.Circle)) :=
    funext (circleSupport_body a K)
  rw [he, OctagonalFourier.coefficient_shift]

/-- Fourier rotation of the actual curvature, including every integer
frequency and the zero and translation modes. -/
theorem curvature_coefficient_body (a : ℝ) (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℤ) :
    curvatureComplexCoefficient (body a K) 1 n =
      fourier n (a : OctagonalFourier.Circle) * curvatureComplexCoefficient K 1 n := by
  rw [curvatureComplexCoefficient_eq, centered_curvature_coefficient_int _ (body_width a K hw),
    support_coefficient_body, curvatureComplexCoefficient_eq,
    centered_curvature_coefficient_int K hw]
  simp only [Complex.real_smul]
  ring

theorem curvature_coefficient_norm_body (a : ℝ) (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℤ) :
    ‖curvatureComplexCoefficient (body a K) 1 n‖ = ‖curvatureComplexCoefficient K 1 n‖ := by
  rw [curvature_coefficient_body a K hw, norm_mul, JointHarmonicIntegration.character_norm,
    one_mul]

def alignmentAngle (K : ConvexBody) : ℝ :=
  Complex.arg (-star (JointHarmonicIntegration.unitDirection
    (curvatureComplexCoefficient K 1 7))) / 7

def alignedBody (K : ConvexBody) : ConvexBody := body (alignmentAngle K) K

theorem alignment_character (K : ConvexBody) :
    fourier 7 (alignmentAngle K : OctagonalFourier.Circle) =
      -star (JointHarmonicIntegration.unitDirection (curvatureComplexCoefficient K 1 7)) := by
  exact SeventhHarmonicBound.phaseShift_character _
    (by simp [JointHarmonicIntegration.unitDirection_norm])

theorem aligned_width (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    HasConstantWidth (alignedBody K).carrier 1 := body_width _ K hw

theorem aligned_area (K : ConvexBody) : (alignedBody K).area = K.area := body_area _ K

theorem aligned_coefficient (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    curvatureComplexCoefficient (alignedBody K) 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ) := by
  rw [alignedBody, curvature_coefficient_body _ K hw, alignment_character,
    neg_mul, JointHarmonicIntegration.unitDirection_alignment]

theorem aligned_seventh_real (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    curvatureComplexCoefficient (alignedBody K) 1 7 =
      -(‖curvatureComplexCoefficient (alignedBody K) 1 7‖ : ℂ) := by
  rw [show ‖curvatureComplexCoefficient (alignedBody K) 1 7‖ =
      ‖curvatureComplexCoefficient K 1 7‖ from curvature_coefficient_norm_body _ K hw 7]
  exact aligned_coefficient K hw

/-- The fixed-phase weighted defect of the rotated body is the minimal
seventh-harmonic defect of the original body. -/
theorem aligned_defect (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ActualRecovery.seventhDefect (alignedBody K) =
      2 / Real.pi - 2 * ‖curvatureComplexCoefficient K 1 7‖ := by
  rw [ActualRecovery.seventhDefect_eq _ (aligned_width K hw), aligned_coefficient K hw]
  simp only [Complex.neg_re, Complex.ofReal_re]
  ring

theorem aligned_defect_bounds (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ActualRecovery.seventhDefect (alignedBody K) ∈ Icc 0 (2 / Real.pi) := by
  rw [aligned_defect K hw]
  exact SeventhHarmonicBound.seventh_defect_bounds K hw

/-- An actual containing triangle obtained after phase normalization pulls
back with exactly the same area. -/
theorem pullback_triangle (K : ConvexBody) (T : RightTriangle)
    (hT : T.Contains (alignedBody K).carrier) :
    ∃ U : RightTriangle, U.Contains K.carrier ∧ U.area = T.area ∧
      (U.Isosceles ↔ T.Isosceles) := by
  let S := similarity (alignmentAngle K)
  refine ⟨S.symm.triangle T, S.pullback_contains K T hT, ?_,
    S.symm.triangle_isosceles_iff T⟩
  rw [S.symm.triangle_area]
  simp [S, similarity, BodySimilarity.symm]

end Linderholm.RotationNormalization
