/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.IsoscelesProximityConstants
public import Linderholm.NearMomentAliases

/-!
# Preliminary localization of an actual isosceles competitor

The coarse full-spectrum estimate first gives G < 1/200. The sharper
projected estimate then gives G < 1/500 and seventh defect < 1/10.
The argument compares quadratic deficits directly and uses exact secants.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

namespace Linderholm.IsoscelesProximity

open SpectralEnvelope

def required (G : ℝ) : ℝ := pLo / 4 - (betaHi - G) ^ 2 / (2 * ratioFloor)
def oldGap (x G : ℝ) : ℝ :=
  aHi + pHi * x ^ 2 / 240 + etaHi * G - required G
def actualAmplitude (K : ConvexBody) : ℝ := 2 * ‖curvatureComplexCoefficient K 1 7‖

theorem competitor_comparison (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    ratioFloor * K.area ≤ (SupportModel.legMean - isoscelesAmplitude K) ^ 2 / 2 := by
  have h := (isoscelesExtremal_iff_minimum K hw).mp hcomp
  change isoscelesConstant * K.area ≤
    (SupportModel.legMean - isoscelesAmplitude K) ^ 2 / 2 at h
  exact (mul_le_mul_of_nonneg_right reference_ratio_gt.le K.area_nonneg).trans h

theorem required_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    required (isoscelesAmplitude K) ≤ areaDeficit K 1 := by
  have h := competitor_comparison K hw hcomp
  have hs := Analytic.square_monotone (isosceles_minimum_leg_pos K hw).le
    (sub_le_sub_right beta_bounds.2 (isoscelesAmplitude K))
  have harea : K.area ≤ (betaHi - isoscelesAmplitude K) ^ 2 / (2 * ratioFloor) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) ratioFloor_pos)).mpr
    nlinarith
  unfold required areaDeficit
  norm_num only [one_pow, mul_one]
  linarith [pi_bounds.1]

theorem coarse_small_gap {G : ℝ} (hlo : (1 / 200 : ℝ) ≤ G) (hhi : G ≤ 13 / 100) :
    (betaHi - G) ^ 2 / 2 < ratioFloor * (pLo * (47 / 192 - (3 / 2) * G ^ 2)) := by
  have h := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  norm_num [betaHi, sHi, ratioFloor, pLo] at *
  nlinarith

theorem coarse_large_gap :
    (betaHi - 13 / 100) ^ 2 / 2 < ratioFloor * (7 * pLo / 32) := by
  norm_num [betaHi, sHi, ratioFloor, pLo]

theorem coarse_amplitude_lt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    isoscelesAmplitude K < (1 / 200 : ℝ) := by
  by_contra hn
  have hG : (1 / 200 : ℝ) ≤ isoscelesAmplitude K := le_of_not_gt hn
  have hG0 := (isoscelesAmplitude_bounds K hw).1
  have hpos := (isosceles_minimum_leg_pos K hw).le
  have hcomp' := competitor_comparison K hw hcomp
  by_cases hsmall : isoscelesAmplitude K ≤ 13 / 100
  · have hq : 0 ≤ (47 / 192 : ℝ) - (3 / 2) * isoscelesAmplitude K ^ 2 := by nlinarith
    have harea := (mul_le_mul_of_nonneg_right pi_bounds.1 hq).trans (coarse_area_lower K hw)
    have hs := Analytic.square_monotone hpos
      (sub_le_sub_right beta_bounds.2 (isoscelesAmplitude K))
    have hprod := mul_le_mul_of_nonneg_left harea ratioFloor_pos.le
    linarith [coarse_small_gap hG hsmall]
  · have hlarge : (13 / 100 : ℝ) ≤ isoscelesAmplitude K := le_of_lt (lt_of_not_ge hsmall)
    have hs := Analytic.square_monotone hpos
      (show SupportModel.legMean - isoscelesAmplitude K ≤ betaHi - 13 / 100 by
        linarith [beta_bounds.2])
    have harea : 7 * pLo / 32 ≤ K.area :=
      (by linarith [pi_bounds.1] : 7 * pLo / 32 ≤ 7 * Real.pi / 32).trans
        (universal_area_lower K hw)
    have hprod := mul_le_mul_of_nonneg_left harea ratioFloor_pos.le
    linarith [coarse_large_gap]

theorem coarse_cutoff_below_critical : (1 / 200 : ℝ) ≤ criticalAmplitude := by
  unfold criticalAmplitude
  apply (le_div_iff₀ (by positivity : 0 < 112 * Real.sqrt 2)).mpr
  have hs := sqrt_two_bounds.2
  norm_num [sHi] at hs
  linarith

theorem constantTerm_upper : constantTerm ≤ aHi := by
  have hp := mul_le_mul pi_bounds.2
    (show invisibleCap ≤ energyHi by
      unfold invisibleCap energyHi; linarith [sqrt_two_bounds.2])
    (show 0 ≤ invisibleCap by unfold invisibleCap; positivity)
    (by norm_num [pHi] : 0 ≤ pHi)
  have hB := mul_le_mul_of_nonneg_right pi_bounds.2
    (show 0 ≤ JointHarmonic.energyBound by exact sq_nonneg _)
  unfold constantTerm aHi
  linarith

theorem amplitudeSlope_upper : amplitudeSlope ≤ etaHi := by
  have hs0 : 0 ≤ Real.sqrt 2 - 1 := by
    have h := sqrt_two_bounds.1
    norm_num [sLo] at h
    linarith
  have hp := mul_le_mul pi_bounds.2
    (show Real.sqrt 2 - 1 ≤ sHi - 1 by linarith [sqrt_two_bounds.2]) hs0
    (by norm_num [pHi] : 0 ≤ pHi)
  unfold amplitudeSlope etaHi
  linarith

theorem actualAmplitude_bounds (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    0 ≤ actualAmplitude K ∧ actualAmplitude K ≤ mHi := by
  refine ⟨by unfold actualAmplitude; positivity, ?_⟩
  exact (SeventhHarmonicBound.actual_curvature_seventh_amplitude K hw).trans seventh_upper

theorem actual_old_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hG : isoscelesAmplitude K ≤ criticalAmplitude) :
    areaDeficit K 1 ≤ aHi + pHi * actualAmplitude K ^ 2 / 240 + etaHi * isoscelesAmplitude K := by
  have h := area_envelope K hw hG
  have he : seventhEnergy K = actualAmplitude K ^ 2 := by
    simp [seventhEnergy, actualAmplitude, curvatureCoefficient,
      RealFourier.curvatureComplexCoefficient_eq, mul_pow]
  rw [he] at h
  have hp := mul_le_mul_of_nonneg_right pi_bounds.2 (sq_nonneg (actualAmplitude K))
  have heta := mul_le_mul_of_nonneg_right amplitudeSlope_upper (isoscelesAmplitude_bounds K hw).1
  linarith [constantTerm_upper]

theorem oldGap_mono_amplitude {x y G : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    oldGap x G ≤ oldGap y G := by
  have hs := Analytic.square_monotone hx hxy
  have hp := mul_le_mul_of_nonneg_left hs (show 0 ≤ pHi by norm_num [pHi])
  unfold oldGap
  linarith

theorem oldGap_antitone {x u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 / 200) :
    oldGap x v ≤ oldGap x u := by
  have hcoef : etaHi + (u + v - 2 * betaHi) / (2 * ratioFloor) ≤ 0 := by
    have hd : (u + v - 2 * betaHi) / (2 * ratioFloor) ≤ -etaHi := by
      apply (div_le_iff₀ (mul_pos (by norm_num) ratioFloor_pos)).mpr
      norm_num [etaHi, pHi, sHi, betaHi, ratioFloor] at *
      linarith
    linarith
  have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) hcoef
  have he : oldGap x v - oldGap x u =
      (v - u) * (etaHi + (u + v - 2 * betaHi) / (2 * ratioFloor)) := by
    unfold oldGap required
    ring
  linarith

theorem old_endpoint_amplitude : oldGap mHi (1 / 500) < 0 := by
  norm_num [oldGap, required, aHi, energyHi, etaHi, mHi, pLo, pHi, sHi,
    betaHi, ratioFloor, JointHarmonic.energyBound, JointHarmonic.amplitudeBound]

theorem old_endpoint_defect : oldGap (mHi - 1 / 10) 0 < 0 := by
  norm_num [oldGap, required, aHi, energyHi, etaHi, mHi, pLo, pHi, sHi,
    betaHi, ratioFloor, JointHarmonic.energyBound, JointHarmonic.amplitudeBound]

theorem preliminary_amplitude_lt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    isoscelesAmplitude K < (1 / 500 : ℝ) := by
  have hcoarse := coarse_amplitude_lt K hw hcomp
  have hGcrit := hcoarse.le.trans coarse_cutoff_below_critical
  have hx := actualAmplitude_bounds K hw
  have hD := actual_old_upper K hw hGcrit
  have hL := required_le K hw hcomp
  by_contra hn
  have hlow : (1 / 500 : ℝ) ≤ isoscelesAmplitude K := le_of_not_gt hn
  have hmono := oldGap_mono_amplitude (G := isoscelesAmplitude K) hx.1 hx.2
  have hanti := oldGap_antitone (x := mHi) (by norm_num : (0 : ℝ) ≤ 1 / 500) hlow hcoarse.le
  have hzero : 0 ≤ oldGap (actualAmplitude K) (isoscelesAmplitude K) := by
    unfold oldGap
    linarith
  linarith [old_endpoint_amplitude]

theorem preliminary_defect_lt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    ActualRecovery.seventhDefect K < (1 / 10 : ℝ) := by
  have hG := coarse_amplitude_lt K hw hcomp
  have hD := actual_old_upper K hw (hG.le.trans coarse_cutoff_below_critical)
  have hL := required_le K hw hcomp
  have hx := actualAmplitude_bounds K hw
  have he := ActualRecovery.seventhDefect_eq K hw
  rw [hphase] at he
  simp only [Complex.neg_re, Complex.ofReal_re] at he
  by_contra hn
  have heLo : (1 / 10 : ℝ) ≤ ActualRecovery.seventhDefect K := le_of_not_gt hn
  have hxy : actualAmplitude K ≤ mHi - 1 / 10 := by
    unfold actualAmplitude
    linarith [seventh_upper]
  have hm := oldGap_mono_amplitude (G := isoscelesAmplitude K) hx.1 hxy
  have ha := oldGap_antitone (x := mHi - 1 / 10) (u := 0) (by norm_num)
    (isoscelesAmplitude_bounds K hw).1 hG.le
  have hz : 0 ≤ oldGap (actualAmplitude K) (isoscelesAmplitude K) := by
    unfold oldGap
    linarith
  linarith [old_endpoint_defect]

end Linderholm.IsoscelesProximity
