/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.FarScalars

/-!
# The actual farther-range contradiction

Every Fourier, aspect-descent, and comparison-family premise is discharged
for the body. The only normalization is the explicit seventh phase,
supplied for arbitrary bodies by `RotationNormalization`.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.ActualFarExclusion

open FarSpectral FarScalars AspectDescent SpectralEnvelope

theorem required_le_of_area_comparison (K : ConvexBody) {g : ℝ}
    (harea : Far.c₀ * K.area ≤ (SupportModel.legMean - g) ^ 2 / 2) :
    required g ≤ areaDeficit K 1 := by
  have hc := Far.c₀_pos
  have hK : K.area ≤ (SupportModel.legMean - g) ^ 2 / (2 * Far.c₀) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Far.c₀)).mpr
    nlinarith
  unfold required areaDeficit
  norm_num only [one_pow, mul_one]
  linarith

theorem isosceles_required (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hcomp : RightExtremal K Far.c₀) : required (isoscelesAmplitude K) ≤ areaDeficit K 1 :=
  required_le_of_area_comparison K (AspectComparison.isosceles_comparison K hw hcomp)

theorem derivative_gain_at_balance (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (he : ActualRecovery.seventhDefect K ∈ Icc (1 / 6 : ℝ) (2 / 5))
    (hG : isoscelesAmplitude K ≤ balanceAmplitude (ActualRecovery.seventhDefect K)) :
    balanceAmplitude (ActualRecovery.seventhDefect K) / Real.sqrt 2 ≤
      guaranteedDerivative K ^ 2 / (2 * length) := by
  let e := ActualRecovery.seventhDefect K
  let x := xValue e
  have hx := x_bounds he
  change 0 ≤ x ∧ x ≤ 47 / 100 at hx
  have hj0 : 0 ≤ guaranteedDerivative K := le_max_right _ _
  have hbase : alphaZero * x - kappa * isoscelesAmplitude K ≤ guaranteedDerivative K := by
    have h := le_max_left (alphaZero * seventhAmplitude K - kappa * isoscelesAmplitude K) 0
    rw [aligned_amplitude K hw hphase] at h
    exact h
  have hkg := mul_le_mul_of_nonneg_left hG AspectBounds.kappa_nonneg
  have hmargin := mul_le_mul_of_nonneg_right (AspectBounds.far_derivative_margin hx.1 hx.2) hx.1
  have hj : (7 / 50 : ℝ) * x ≤ guaranteedDerivative K := by
    change kappa * isoscelesAmplitude K ≤ kappa * (x ^ 2 / 160) at hkg
    nlinarith
  have hsq := Analytic.square_monotone (mul_nonneg (by norm_num) hx.1) hj
  have hscale := mul_le_mul_of_nonneg_right AspectBounds.far_derivative_square (sq_nonneg x)
  have hroot : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqscale := mul_le_mul_of_nonneg_left hsq hroot.le
  apply (div_le_div_iff₀ hroot (mul_pos (by norm_num) length_pos)).mpr
  change (x ^ 2 / 160) * (2 * length) ≤ guaranteedDerivative K ^ 2 * Real.sqrt 2
  nlinarith

theorem required_at_balance (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : RightExtremal K Far.c₀)
    (he : ActualRecovery.seventhDefect K ∈ Icc (1 / 6 : ℝ) (2 / 5))
    (hG : isoscelesAmplitude K ≤ balanceAmplitude (ActualRecovery.seventhDefect K)) :
    required (balanceAmplitude (ActualRecovery.seventhDefect K)) ≤ areaDeficit K 1 := by
  have hgain := derivative_gain_at_balance K hw hphase he hG
  have hqpos := descent_value_pos K hw (le_max_right _ _) (derivative_lower_bound K hw)
  have hsq := Analytic.square_monotone hqpos.le (sub_le_sub_left hgain mean)
  rw [normalized_square] at hsq
  have harea := (actual_aspect_comparison K hw hcomp).trans hsq
  exact required_le_of_area_comparison K harea

/-- No actual heptagon competitor has aligned seventh deficit in
[1/6,2/5]. The final exact scalar certificate was proved independently. -/
theorem far_contradiction (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : RightExtremal K (rightConstantAt z))
    (he : ActualRecovery.seventhDefect K ∈ Icc (1 / 6 : ℝ) (2 / 5)) : False := by
  have hc := AspectBounds.floor_competitor K hz hcomp
  have hG : isoscelesAmplitude K ≤ (9 / 1000 : ℝ) :=
    (OuterRange.actual_outer_exclusions K hw hz hcomp).1.le
  have hnegative := Far.pi_sqrt_two_negative he
  rw [← gap_at_balance] at hnegative
  by_cases hsmall : isoscelesAmplitude K ≤ balanceAmplitude (ActualRecovery.seventhDefect K)
  · have hcrit := hsmall.trans (balance_bounds he).2
    have hupper := (actual_low K hw hphase hcrit).trans
      (low_monotone (ActualRecovery.seventhDefect_nonneg K hw)
        (isoscelesAmplitude_bounds K hw).1 hsmall)
    have hlower := required_at_balance K hw hphase hc he hsmall
    linarith
  · have hG0 : balanceAmplitude (ActualRecovery.seventhDefect K) ≤ isoscelesAmplitude K :=
      le_of_lt (lt_of_not_ge hsmall)
    have hupper : areaDeficit K 1 ≤
        if isoscelesAmplitude K ≤ criticalAmplitude then
          low (ActualRecovery.seventhDefect K) (isoscelesAmplitude K)
        else high (ActualRecovery.seventhDefect K) (isoscelesAmplitude K) := by
      split_ifs with ht
      · exact actual_low K hw hphase ht
      · exact actual_high K hw hphase
    have hgap := gap_le_at_balance he hG0 hG
    have hlower := isosceles_required K hw hc
    linarith

end Linderholm.ActualFarExclusion
