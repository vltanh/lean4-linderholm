/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.PerturbationArea
public import Linderholm.HeptagonAmplitude
public import Linderholm.QuadraticTriangleResponse
public import Linderholm.SwitchMomentFold

/-!
# The local inequality forced by an actual geometric competitor

The area expansion and calibrated fourteen-sample mean are combined with
the actual containing-triangle comparison. All perturbation terms refer
to the original body's support and curvature.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Linderholm.LocalCompetitor

open CurvaturePerturbationEnergy

theorem scalar_comparison {A H S L E d : ℝ} (hA : 0 < A) (hH : 0 < H) (hS : 0 < S)
    (hcomp : (H ^ 2 / (A * S)) * (A + L - E) ≤ (H - d) ^ 2 / S) :
    L + (2 * A / H) * d ≤ E + (A / H ^ 2) * d ^ 2 := by
  have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hS).mp hcomp) hA.le
  have he : (H ^ 2 / (A * S) * (A + L - E) * S) * A = H ^ 2 * (A + L - E) := by
    field_simp [hA.ne', hS.ne']
    <;> ring
  rw [he] at h
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hH)).mp
  have hl : (L + 2 * A / H * d) * H ^ 2 = L * H ^ 2 + 2 * A * H * d := by
    field_simp [hH.ne']
    <;> ring
  have hr : (E + A / H ^ 2 * d ^ 2) * H ^ 2 = E * H ^ 2 + A * d ^ 2 := by
    field_simp [hH.ne']
    <;> ring
  rw [hl, hr]
  nlinarith only [h]

theorem right_area_comparison (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) (hcomp : RightExtremal K (rightConstantAt z)) :
    linearVariation K + (2 * heptagonArea / heptagonH z) *
      (ActualRecovery.globalMaximum K z - MiddleConstants.referenceAmplitude z) ≤
        actualEnergy K + (heptagonArea / heptagonH z ^ 2) *
          (ActualRecovery.globalMaximum K z - MiddleConstants.referenceAmplitude z) ^ 2 := by
  apply scalar_comparison heptagonArea_pos (heptagonH_pos hz.pos) (heptagonS_pos hz.pos)
  have hα : heptagonAlpha z ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr hz.pos, Real.arctan_lt_pi_div_two z⟩
  have h := AspectComparison.reflected_comparison K hw hα hcomp
  rw [area_expansion K hw, OuterRange.reference_mean_eq] at h
  change heptagonH z ^ 2 / (heptagonArea * heptagonS z) *
    (heptagonArea + linearVariation K - actualEnergy K) ≤ _ at h
  convert h using 1
  congr 2
  unfold ActualRecovery.globalMaximum MiddleConstants.referenceAmplitude
  ring

theorem right_calibrated_comparison (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) (hcomp : RightExtremal K (rightConstantAt z)) :
    (154 / 125 : ℝ) * (∫ u in (0 : ℝ)..heptagonL,
      (heptagonL - u) * DihedralAverage.density K u) +
      (2 * heptagonArea / heptagonH z) * ActualRecovery.spread K z ≤
        actualEnergy K + (heptagonArea / heptagonH z ^ 2) *
          (ActualRecovery.globalMaximum K z - MiddleConstants.referenceAmplitude z) ^ 2 := by
  have hcal := DihedralAverage.weighted_local_calibration K hw hz
  rw [← linearVariation_folded K hw] at hcal
  exact hcal.trans (right_area_comparison K hw hz hcomp)

theorem right_quadratic_coefficient_le {z : ℝ} (hz : RootSpecification z) :
    (heptagonArea / heptagonH z ^ 2) * (heptagonS z / 2) ≤ (27 / 100 : ℝ) := by
  have hA := heptagonArea_pos
  have hS := heptagonS_pos hz.pos
  have hH := heptagonH_pos hz.pos
  have hr := OuterRange.reference_ratio_gt hz
  unfold rightConstantAt OuterRange.ratioFloor at hr
  have h := (lt_div_iff₀ (mul_pos hA hS)).mp hr
  rw [show (heptagonArea / heptagonH z ^ 2) * (heptagonS z / 2) =
    (heptagonArea * heptagonS z / 2) / heptagonH z ^ 2 by ring]
  apply (div_le_iff₀ (sq_pos_of_pos hH)).mpr
  nlinarith [mul_pos hA hS]

/-- RT7 for an actual competitor, with every response, area, calibration,
and moment premise discharged. No small-defect assumption is needed. -/
theorem right_competitor (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) (hcomp : RightExtremal K (rightConstantAt z)) :
    (11 / 250 : ℝ) * SwitchPrimitive.localMoment K +
      (2 * heptagonArea / heptagonH z) * ActualRecovery.spread K z ≤
        (127 / 100 : ℝ) * actualEnergy K := by
  have hα : heptagonAlpha z ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr hz.pos, Real.arctan_lt_pi_div_two z⟩
  have hresponse := QuadraticTriangleResponse.reflected_amplitude_sq_le K hw hα
  rw [HeptagonAmplitude.reference_reflected_amplitude hz] at hresponse
  change (ActualRecovery.globalMaximum K z - MiddleConstants.referenceAmplitude z) ^ 2 ≤
    (heptagonS z / 2) * actualEnergy K at hresponse
  have hc : 0 ≤ heptagonArea / heptagonH z ^ 2 :=
    div_nonneg heptagonArea_pos.le (sq_nonneg _)
  have hquad := mul_le_mul_of_nonneg_left hresponse hc
  have hcoef := mul_le_mul_of_nonneg_right (right_quadratic_coefficient_le hz)
    (actualEnergy_nonneg K)
  rw [mul_assoc] at hcoef
  have hcal := right_calibrated_comparison K hw hz hcomp
  rw [SwitchPrimitive.localMoment_folded K hw]
  nlinarith only [hcal, hquad, hcoef]

end Linderholm.LocalCompetitor
