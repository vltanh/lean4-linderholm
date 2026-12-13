/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.TailScalars
public import Linderholm.ActualFarExclusion

/-!
# Actual exclusion of seventh deficit at least 2/5

The rational split is applied to the actual global amplitude and actual
aspect descent. The low-amplitude case uses the seventh coefficient and
its paired twenty-first test; the remaining cases use actual isosceles
triangles. Every scalar bound is outward and proved exactly.

-/

@[expose] public section
noncomputable section

namespace Linderholm.ActualTailExclusion

open SpectralEnvelope FarSpectral AspectDescent AspectBounds TailScalars

theorem constantTerm_le : constantTerm ≤ aCeiling := by
  have hs0 : 0 ≤ 2 + Real.sqrt (2 : ℝ) := by positivity
  have hprod := mul_le_mul Far.pi_enclosure.2
    (show 2 + Real.sqrt 2 ≤ 2 + Far.sHi by linarith [Far.sqrt_two_enclosure.2])
    hs0 (by norm_num [Far.pHi] : 0 ≤ Far.pHi)
  have hB : 0 ≤ JointHarmonic.energyBound := sq_nonneg _
  have hBprod := mul_le_mul_of_nonneg_right Far.pi_enclosure.2 hB
  unfold constantTerm invisibleCap aCeiling
  linarith

theorem amplitudeSlope_le : amplitudeSlope ≤ etaCeiling := by
  have hs0 : 0 ≤ Real.sqrt 2 - 1 := by linarith [FarScalars.sqrt_two_bounds.1]
  have h := mul_le_mul Far.pi_enclosure.2
    (show Real.sqrt 2 - 1 ≤ Far.sHi - 1 by linarith [Far.sqrt_two_enclosure.2])
    hs0 (by norm_num [Far.pHi] : 0 ≤ Far.pHi)
  unfold amplitudeSlope etaCeiling
  linarith

theorem actual_low_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hG : isoscelesAmplitude K ≤ criticalAmplitude) :
    areaDeficit K 1 ≤ aCeiling + xiCeiling * xValue (ActualRecovery.seventhDefect K) ^ 2 +
      etaCeiling * isoscelesAmplitude K := by
  have h := area_envelope K hw hG
  rw [MiddleSpectral.aligned_seventh_energy K hw hphase] at h
  have hpi := mul_le_mul_of_nonneg_right Far.pi_enclosure.2
    (sq_nonneg (xValue (ActualRecovery.seventhDefect K)))
  have heta := mul_le_mul_of_nonneg_right amplitudeSlope_le (isoscelesAmplitude_bounds K hw).1
  unfold xiCeiling xValue at hpi ⊢
  linarith [constantTerm_le]

theorem x_tail_bounds (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (he : (2 / 5 : ℝ) ≤ ActualRecovery.seventhDefect K) :
    0 ≤ xValue (ActualRecovery.seventhDefect K) ∧
      xValue (ActualRecovery.seventhDefect K) ≤ xCeiling := by
  have hnorm : 0 ≤ seventhAmplitude K := by unfold seventhAmplitude; positivity
  rw [aligned_amplitude K hw hphase] at hnorm
  have hp : 2 / Real.pi ≤ 2 / Far.pLo := by
    apply (div_le_div_iff₀ Real.pi_pos Far.pLo_pos).mpr
    linarith [Far.pi_enclosure.1]
  exact ⟨hnorm, by unfold xValue xCeiling; linarith⟩

theorem descent_numerator_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hx : 0 ≤ xValue (ActualRecovery.seventhDefect K))
    (hG : isoscelesAmplitude K ≤ splitAmplitude) :
    mean - guaranteedDerivative K ^ 2 / (2 * length) ≤
      numeratorCeiling (xValue (ActualRecovery.seventhDefect K)) := by
  have hG0 := (isoscelesAmplitude_bounds K hw).1
  have hα := mul_le_mul_of_nonneg_right alpha_bounds.1 hx
  have hκ := mul_le_mul kappa_le hG hG0 (by norm_num [kappaHi] : 0 ≤ kappaHi)
  have hraw : alphaLo * xValue (ActualRecovery.seventhDefect K) - kappaHi * splitAmplitude ≤
      alphaZero * xValue (ActualRecovery.seventhDefect K) - kappa * isoscelesAmplitude K := by linarith
  have hj : positivePart (xValue (ActualRecovery.seventhDefect K)) ≤ guaranteedDerivative K := by
    unfold positivePart guaranteedDerivative
    rw [aligned_amplitude K hw hphase]
    exact max_le_max hraw (le_refl 0)
  have hj0 : 0 ≤ positivePart (xValue (ActualRecovery.seventhDefect K)) := le_max_right _ _
  have hjsq := Analytic.square_monotone hj0 hj
  have hdiv : positivePart (xValue (ActualRecovery.seventhDefect K)) ^ 2 / (2 * lengthHi) ≤
      guaranteedDerivative K ^ 2 / (2 * length) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) lengthHi_pos) (mul_pos (by norm_num) length_pos)).mpr
    have h₁ := mul_le_mul_of_nonneg_left (show 2 * length ≤ 2 * lengthHi by linarith [length_bounds.2])
      (sq_nonneg (positivePart (xValue (ActualRecovery.seventhDefect K))))
    have h₂ := mul_le_mul_of_nonneg_right hjsq
      (mul_nonneg (show 0 ≤ (2 : ℝ) by norm_num) lengthHi_pos.le)
    nlinarith
  unfold numeratorCeiling
  linarith [mean_bounds.2]

theorem actual_high_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hx : 0 ≤ xValue (ActualRecovery.seventhDefect K) ∧
      xValue (ActualRecovery.seventhDefect K) ≤ xCeiling)
    (hG : isoscelesAmplitude K ≤ 9 / 1000) :
    areaDeficit K 1 ≤ 9 * Far.pHi * JointHarmonic.energyBound / 2240 +
      Far.pHi * xCeiling ^ 2 / 240 + Far.pHi / 896 +
        7 * Far.pHi * (2 - Far.sLo) * (9 / 1000) ^ 2 := by
  have h := completed_square_area_envelope K hw
  rw [MiddleSpectral.aligned_seventh_energy K hw hphase] at h
  have hx2 := Analytic.square_monotone hx.1 hx.2
  have hG2 := Analytic.square_monotone (isoscelesAmplitude_bounds K hw).1 hG
  have hB : 0 ≤ JointHarmonic.energyBound := sq_nonneg _
  have hBprod := mul_le_mul_of_nonneg_right Far.pi_enclosure.2 hB
  have hxprod := mul_le_mul Far.pi_enclosure.2 hx2
    (sq_nonneg (xValue (ActualRecovery.seventhDefect K))) (by norm_num [Far.pHi] : 0 ≤ Far.pHi)
  have hd : 0 ≤ 2 - Real.sqrt (2 : ℝ) := by linarith [FarScalars.sqrt_two_bounds.2]
  have hpd := mul_le_mul Far.pi_enclosure.2
    (show 2 - Real.sqrt 2 ≤ 2 - Far.sLo by linarith [Far.sqrt_two_enclosure.1])
    hd (by norm_num [Far.pHi] : 0 ≤ Far.pHi)
  have hGprod := mul_le_mul hpd hG2 (sq_nonneg (isoscelesAmplitude K))
    (by norm_num [Far.pHi, Far.sLo] : 0 ≤ Far.pHi * (2 - Far.sLo))
  unfold xValue at hxprod
  nlinarith [Far.pi_enclosure.2]

/-- The entire tail epsilon >= 2/5 is excluded for actual competitors. -/
theorem tail_contradiction (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : RightExtremal K (rightConstantAt z))
    (he : (2 / 5 : ℝ) ≤ ActualRecovery.seventhDefect K) : False := by
  have hc := AspectBounds.floor_competitor K hz hcomp
  have hC := Far.c₀_pos
  have hG0 := (isoscelesAmplitude_bounds K hw).1
  have hG : isoscelesAmplitude K ≤ (9 / 1000 : ℝ) :=
    (OuterRange.actual_outer_exclusions K hw hz hcomp).1.le
  have hx := x_tail_bounds K hw hphase he
  have hleg := isosceles_minimum_leg_pos K hw
  have hbody := AspectComparison.isosceles_comparison K hw hc
  by_cases hcritical : isoscelesAmplitude K ≤ criticalAmplitude
  · have hupper := actual_low_upper K hw hphase hcritical
    by_cases hsmall : isoscelesAmplitude K ≤ splitAmplitude
    · have hq := descent_numerator_le K hw hphase hx.1 hsmall
      have hqpos := descent_value_pos K hw (le_max_right _ _) (derivative_lower_bound K hw)
      have hqsq := Analytic.square_monotone hqpos.le hq
      have hcompq := (actual_aspect_comparison K hw hc).trans hqsq
      have hK : K.area ≤ numeratorCeiling (xValue (ActualRecovery.seventhDefect K)) ^ 2 / Far.c₀ :=
        (le_div_iff₀ hC).mpr (by nlinarith [hcompq])
      have heta := mul_le_mul_of_nonneg_left hsmall TailScalars.eta_nonneg
      have hneg := small_negative hx.1 hx.2
      unfold smallGap at hneg
      unfold areaDeficit at hupper
      norm_num only [one_pow, mul_one] at hupper
      linarith [Far.pi_enclosure.1]
    · have hlarge : splitAmplitude ≤ isoscelesAmplitude K := le_of_lt (lt_of_not_ge hsmall)
      have hsquare := Analytic.square_monotone hleg.le
        (sub_le_sub_right OuterRange.beta_le (isoscelesAmplitude K))
      have hK : K.area ≤ (OuterRange.betaCeiling - isoscelesAmplitude K) ^ 2 / (2 * Far.c₀) := by
        apply (le_div_iff₀ (by positivity : 0 < 2 * Far.c₀)).mpr
        nlinarith
      have hx2 := Analytic.square_monotone hx.1 hx.2
      have hxw := mul_le_mul_of_nonneg_left hx2 xi_pos.le
      have hneg := large_negative hlarge hG
      unfold largeGap at hneg
      unfold areaDeficit at hupper
      norm_num only [one_pow, mul_one] at hupper
      linarith [Far.pi_enclosure.1]
  · have hlarge : (3 / 500 : ℝ) ≤ isoscelesAmplitude K :=
      FarScalars.critical_bounds.1.trans (le_of_lt (lt_of_not_ge hcritical))
    have hsquare := Analytic.square_monotone hleg.le
      (show SupportModel.legMean - isoscelesAmplitude K ≤ OuterRange.betaCeiling - 3 / 500 by
        linarith [OuterRange.beta_le])
    have hK : K.area ≤ (OuterRange.betaCeiling - 3 / 500) ^ 2 / (2 * Far.c₀) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * Far.c₀)).mpr
      nlinarith
    have hupper := actual_high_upper K hw hphase hx hG
    have hneg := high_negative
    unfold highGap at hneg
    unfold areaDeficit at hupper
    norm_num only [one_pow, mul_one] at hupper
    linarith [Far.pi_enclosure.1]

end Linderholm.ActualTailExclusion
