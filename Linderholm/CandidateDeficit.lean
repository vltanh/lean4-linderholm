/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.ActualRecovery
public import Linderholm.OuterRange
public import Linderholm.MiddleBalance

/-!
# Required deficits of actual heptagon competitors

The lower bounds in the scalar exclusions follow from actual containing
triangles. The global spread parameter is defined from actual amplitudes
and the actual weighted seventh defect. Its nonnegativity follows later
from the Green calibration and is not asserted without that argument.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

namespace Linderholm.CandidateDeficit

open RealFourier

def gamma (K : ConvexBody) (z : ℝ) : ℝ :=
  AspectComparison.reflectedAmplitude K (heptagonAlpha z) -
    MiddleConstants.referenceAmplitude z +
      (81 * Real.pi / 14000) * ActualRecovery.seventhDefect K

theorem numerator_identity (K : ConvexBody) (z : ℝ) :
    SupportModel.numeratorMean (heptagonAlpha z) -
      AspectComparison.reflectedAmplitude K (heptagonAlpha z) =
      heptagonH z + (81 * Real.pi / 14000) * ActualRecovery.seventhDefect K - gamma K z := by
  rw [OuterRange.reference_mean_eq]
  unfold gamma MiddleConstants.referenceAmplitude
  ring

theorem rightRequired_identity (K : ConvexBody) {z : ℝ} (hz : RootSpecification z) :
    MiddleBalance.rightRequired z (ActualRecovery.seventhDefect K) (gamma K z) =
      Real.pi / 4 -
        (SupportModel.numeratorMean (heptagonAlpha z) -
          AspectComparison.reflectedAmplitude K (heptagonAlpha z)) ^ 2 /
            (rightConstantAt z * heptagonS z) := by
  have hH : heptagonH z ≠ 0 := by
    have h := (MiddleConstants.geometry_contained hz 1).1
    change (MiddleConstants.tightHBox.lower : ℝ) ≤ heptagonH z at h
    norm_num [MiddleConstants.tightHBox] at h
    linarith
  have hA : heptagonArea ≠ 0 := ne_of_gt heptagonArea_pos
  have hS : heptagonS z ≠ 0 := ne_of_gt (heptagonS_pos hz.pos)
  rw [numerator_identity]
  unfold MiddleBalance.rightRequired Analytic.requiredDeficit rightConstantAt
  field_simp [hH, hA, hS]
  <;> ring

theorem rightRequired_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) (hcomp : RightExtremal K (rightConstantAt z)) :
    MiddleBalance.rightRequired z (ActualRecovery.seventhDefect K) (gamma K z) ≤
      areaDeficit K 1 := by
  have hα : heptagonAlpha z ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr hz.pos, Real.arctan_lt_pi_div_two z⟩
  have hcompare := AspectComparison.reflected_comparison K hw hα hcomp
  have hS := heptagonS_pos hz.pos
  have hC : 0 < rightConstantAt z :=
    lt_trans (by norm_num [OuterRange.ratioFloor]) (OuterRange.reference_ratio_gt hz)
  have hc := (le_div_iff₀ hS).mp hcompare
  have harea : K.area ≤
      (SupportModel.numeratorMean (heptagonAlpha z) -
        AspectComparison.reflectedAmplitude K (heptagonAlpha z)) ^ 2 /
          (rightConstantAt z * heptagonS z) := by
    apply (le_div_iff₀ (mul_pos hC hS)).mpr
    nlinarith only [hc]
  rw [rightRequired_identity K hz]
  unfold areaDeficit
  norm_num only [one_pow, mul_one]
  linarith

theorem isoRequired_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) (hcomp : RightExtremal K (rightConstantAt z)) :
    MiddleBalance.isoRequired z (isoscelesAmplitude K) ≤ areaDeficit K 1 := by
  have hcompare := AspectComparison.isosceles_comparison K hw hcomp
  have hmean : SupportModel.legMean = isoscelesBeta := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hspos := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    unfold SupportModel.legMean isoscelesBeta
    field_simp [ne_of_gt hspos]
    nlinarith only [hs]
  rw [hmean] at hcompare
  have hC : 0 < rightConstantAt z :=
    lt_trans (by norm_num [OuterRange.ratioFloor]) (OuterRange.reference_ratio_gt hz)
  have harea : K.area ≤
      (isoscelesBeta - isoscelesAmplitude K) ^ 2 / (2 * rightConstantAt z) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hC)).mpr
    change rightConstantAt z * K.area ≤
      (isoscelesBeta - isoscelesAmplitude K) ^ 2 / 2 at hcompare
    nlinarith only [hcompare]
  unfold MiddleBalance.isoRequired areaDeficit
  norm_num only [one_pow, mul_one]
  linarith

theorem max_required_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) (hcomp : RightExtremal K (rightConstantAt z)) :
    max (MiddleBalance.isoRequired z (isoscelesAmplitude K))
      (MiddleBalance.rightRequired z (ActualRecovery.seventhDefect K) (gamma K z)) ≤
      areaDeficit K 1 :=
  max_le (isoRequired_le K hw hz hcomp) (rightRequired_le K hw hz hcomp)

theorem gamma_cap (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) (hcomp : RightExtremal K (rightConstantAt z)) :
    gamma K z ≤ 9 / 1000 - MiddleConstants.referenceAmplitude z +
      (81 * Real.pi / 14000) * ActualRecovery.seventhDefect K := by
  have hM := (OuterRange.actual_outer_exclusions K hw hz hcomp).2
  unfold gamma
  linarith

end Linderholm.CandidateDeficit
