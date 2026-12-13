/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.LocalCompetitor
public import Linderholm.IsoscelesProximityConstants

/-!
# The actual isosceles local competitor inequality

The sharp response bound, exact area variation, genuine isosceles Green
calibration, and actual switch moment yield the local comparison used by
the scalar absorption theorem.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Linderholm.LocalCompetitor

open CurvaturePerturbationEnergy

def referenceLeg : ℝ := isoscelesBeta - heptagonIsoscelesOscillation

theorem referenceLeg_eq : referenceLeg = Real.sqrt 2 * HeptagonIsoCalibration.H := by
  unfold referenceLeg HeptagonIsoCalibration.H
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

theorem referenceLeg_pos : 0 < referenceLeg := by
  rw [referenceLeg_eq]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) HeptagonIsoCalibration.H_pos

theorem iso_factor_lower : (91 / 2000 : ℝ) < HeptagonIsoCalibration.factor := by
  have h := IntervalCertificate.Expr.bounds_sound HeptagonIsoCalibration.boxes
    HeptagonIsoCalibration.values HeptagonIsoCalibration.values_contained
    (HeptagonIsoCalibration.scalarExpr 2) (HeptagonIsoCalibration.scalar_checks 2).1
  rw [HeptagonIsoCalibration.scalarExpr_value] at h
  have hc : (91 / 2000 : ℚ) <
      (IntervalCertificate.Expr.bounds HeptagonIsoCalibration.boxes
        (HeptagonIsoCalibration.scalarExpr 2)).lower := by decide +kernel
  exact lt_of_lt_of_le (by simpa using (Rat.cast_lt (K := ℝ)).2 hc) h.1

theorem isosceles_lambda_lower : (9 / 10 : ℝ) ≤ 2 * heptagonArea / referenceLeg := by
  have hs := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
  have hsu : Real.sqrt (2 : ℝ) < (283 / 200 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have he : 2 * heptagonArea / referenceLeg = 28 * HeptagonIsoCalibration.factor / Real.sqrt 2 := by
    rw [referenceLeg_eq]
    unfold HeptagonIsoCalibration.factor
    field_simp [hs.ne', HeptagonIsoCalibration.H_pos.ne']
    <;> ring
  rw [he]
  apply (le_div_iff₀ hs).mpr
  linarith [iso_factor_lower]

theorem isosceles_quadratic_coefficient_le :
    heptagonArea / referenceLeg ^ 2 ≤ (133 / 500 : ℝ) := by
  have hr := IsoscelesProximity.reference_ratio_gt
  unfold isoscelesConstant IsoscelesProximity.ratioFloor at hr
  change (1884197 / 10 ^ 6 : ℝ) < referenceLeg ^ 2 / (2 * heptagonArea) at hr
  have h := (lt_div_iff₀ (mul_pos (by norm_num) heptagonArea_pos)).mp hr
  apply (div_le_iff₀ (sq_pos_of_pos referenceLeg_pos)).mpr
  nlinarith [heptagonArea_pos]

theorem isosceles_area_comparison (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    linearVariation K + (2 * heptagonArea / referenceLeg) *
      (isoscelesAmplitude K - heptagonIsoscelesOscillation) ≤
        actualEnergy K + (heptagonArea / referenceLeg ^ 2) *
          (isoscelesAmplitude K - heptagonIsoscelesOscillation) ^ 2 := by
  apply scalar_comparison heptagonArea_pos referenceLeg_pos (by norm_num : (0 : ℝ) < 2)
  obtain ⟨_, T, hT, hTK, harea⟩ := exact_isosceles_minimum K hw
  have h := hcomp T hT hTK
  rw [harea, isoscelesMinimumArea, IsoscelesProximity.legMean_eq_beta,
    area_expansion K hw] at h
  unfold isoscelesConstant at h
  convert h using 1
  · unfold referenceLeg
    ring
  · congr 2
    unfold referenceLeg
    ring

/-- The actual isosceles inequality entering local rigidity. -/
theorem isosceles_competitor (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    SwitchPrimitive.localMoment K / 20 + (9 / 10 : ℝ) * DihedralAverage.isoSpread K ≤
      (633 / 500 : ℝ) * actualEnergy K := by
  have hcal := DihedralAverage.iso_weighted_local_calibration K hw
  rw [← linearVariation_folded K hw, ← referenceLeg_eq] at hcal
  have harea := isosceles_area_comparison K hw hcomp
  have hresponse := QuadraticTriangleResponse.isosceles_amplitude_sq_le K hw
  have hquad := mul_le_mul_of_nonneg_left hresponse
    (div_nonneg heptagonArea_pos.le (sq_nonneg referenceLeg))
  have hcoef := mul_le_mul_of_nonneg_right isosceles_quadratic_coefficient_le
    (actualEnergy_nonneg K)
  have hlam := mul_le_mul_of_nonneg_right isosceles_lambda_lower
    (DihedralAverage.isoSpread_nonneg K hw)
  rw [SwitchPrimitive.localMoment_folded K hw]
  nlinarith only [hcal, harea, hquad, hcoef, hlam]

end Linderholm.LocalCompetitor
