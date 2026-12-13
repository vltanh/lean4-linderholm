/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.MiddleSpectral
public import Linderholm.AspectBounds

/-!
# Actual two-mode envelopes for the farther interval

The ninth coefficient is bounded from the true positive curvature moment
and the sharp visible coefficients. Retaining modes seven and nine and
bounding every remaining invisible denominator by 224 yields the two
global envelopes used below. Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Linderholm.FarSpectral

open RealFourier SpectralEnvelope

def slope : ℝ := (80 * Real.sqrt 2 - 32) / Real.pi
def xValue (ε : ℝ) : ℝ := 2 / Real.pi - ε
def low (ε G : ℝ) : ℝ :=
  Real.pi * invisibleCap / 448 + 11 * Real.pi * xValue ε ^ 2 / 1344 +
    9 * Real.pi * (Real.sqrt 2 * ε + slope * G) ^ 2 / 2240 + amplitudeSlope * G
def high (ε G : ℝ) : ℝ :=
  Real.pi / 896 + 11 * Real.pi * xValue ε ^ 2 / 1344 +
    9 * Real.pi * (Real.sqrt 2 * ε + slope * G) ^ 2 / 2240 +
      7 * Real.pi * (2 - Real.sqrt 2) * G ^ 2

theorem slope_nonneg : 0 ≤ slope := by
  have hs : 1 ≤ Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  unfold slope
  exact div_nonneg (by linarith) Real.pi_pos.le

theorem visible_slope_identity :
    (24 + 32 * Real.sqrt 2) * VisibleCoefficients.visibleConstant = slope := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold VisibleCoefficients.visibleConstant slope
  field_simp [Real.pi_ne_zero, hs]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem actual_ninth_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    2 * ‖curvatureComplexCoefficient K 1 9‖ ≤
      Real.sqrt 2 * ActualRecovery.seventhDefect K + slope * isoscelesAmplitude K := by
  have he := ActualRecovery.seventhDefect_nonneg K hw
  have hG := (isoscelesAmplitude_bounds K hw).1
  obtain ⟨h3, h5, h11⟩ := VisibleCoefficients.actual_visible_three_five_eleven K hw
  have hgram := PositiveMoments.actual_curvature_ninth_constraint K hw
  rw [MiddleSpectral.positive_epsilon_eq K hw] at hgram
  simp only [MiddleSpectral.harmonic_norm] at hgram
  have hk : 0 ≤ VisibleCoefficients.visibleConstant := by
    have hs : 1 ≤ Real.sqrt (2 : ℝ) := by
      nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    unfold VisibleCoefficients.visibleConstant
    positivity
  have hprod := mul_le_mul_of_nonneg_left (add_le_add h3 h11) he
  have hgram' : (2 * ‖curvatureComplexCoefficient K 1 9‖ -
      2 * ‖curvatureComplexCoefficient K 1 5‖) ^ 2 ≤
      2 * ActualRecovery.seventhDefect K * (ActualRecovery.seventhDefect K +
        64 * (VisibleCoefficients.visibleConstant * isoscelesAmplitude K)) := by nlinarith
  have h := Analytic.farther_tangent he (mul_nonneg hk hG) (Real.sqrt_nonneg 2)
    (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)) hgram'
    (by nlinarith only [h5] : 2 * ‖curvatureComplexCoefficient K 1 5‖ ≤
      24 * (VisibleCoefficients.visibleConstant * isoscelesAmplitude K))
  rw [← mul_assoc, visible_slope_identity] at h
  exact h

theorem invisibleWeight_two_modes (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    invisibleWeight K ≤ invisibleEnergy K / 224 + 11 * seventhEnergy K / 672 +
      9 * MiddleSpectral.ninthEnergy K / 1120 := by
  let a : ℤ → ℝ := fun m => ‖curvatureCoefficient K (8 * m + 1)‖ ^ 2
  let a7 := ‖curvatureCoefficient K 7‖ ^ 2
  let a9 := ‖curvatureCoefficient K 9‖ ^ 2
  let c7 := ((1 / 48 : ℝ) - 1 / 224) * a7
  let c9 := ((1 / 80 : ℝ) - 1 / 224) * a9
  let upper : ℤ → ℝ := fun m => (1 / 224 : ℝ) * a m +
    (if m = -1 then c7 else 0) + (if m = 1 then c9 else 0)
  have ha := IntegerResidues.class_summable (curvature_sq_summable K hw) 1
  have hu : HasSum upper ((1 / 224 : ℝ) * (∑' m, a m) + c7 + c9) :=
    ((ha.hasSum.mul_left (1 / 224 : ℝ)).add (hasSum_ite_eq (-1 : ℤ) c7)).add
      (hasSum_ite_eq (1 : ℤ) c9)
  have hpoint (m : ℤ) : frequencyWeight K (8 * m + 1) ≤ upper m := by
    by_cases h0 : m = 0
    · subst m
      simp [frequencyWeight, upper, a, curvatureCoefficient, centered_curvature_first_zero K hw]
    · by_cases h7 : m = -1
      · subst m
        norm_num [frequencyWeight, upper, a, c7, a7, curvatureCoefficient_neg, Complex.norm_conj]
        <;> linarith
      · by_cases h9 : m = 1
        · subst m
          norm_num [frequencyWeight, upper, a, c9, a9]
          <;> linarith
        · have hm : 8 * m + 1 ≤ (-15 : ℤ) ∨ 17 ≤ 8 * m + 1 := by omega
          have hd : 224 ≤ ((8 * m + 1 : ℤ) : ℝ) ^ 2 - 1 := by
            rcases hm with hm | hm
            · have h : ((8 * m + 1 : ℤ) : ℝ) ≤ -15 := by exact_mod_cast hm
              nlinarith
            · have h : (17 : ℝ) ≤ ((8 * m + 1 : ℤ) : ℝ) := by exact_mod_cast hm
              nlinarith
          simp only [upper, if_neg h7, if_neg h9, add_zero]
          unfold frequencyWeight
          apply (div_le_iff₀ (by linarith [hd])).mpr
          have h := mul_nonneg (sq_nonneg ‖curvatureCoefficient K (8 * m + 1)‖)
            (show 0 ≤ ((8 * m + 1 : ℤ) : ℝ) ^ 2 - 1 - 224 by linarith)
          dsimp [a]
          nlinarith
  have hsum := Summable.tsum_le_tsum hpoint
    (IntegerResidues.class_summable (frequencyWeight_summable K hw) 1) hu.summable
  rw [hu.tsum_eq] at hsum
  unfold invisibleWeight invisibleEnergy seventhEnergy MiddleSpectral.ninthEnergy
  dsimp [c7, c9, a, a7, a9] at hsum ⊢
  nlinarith

theorem two_mode_envelope (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    areaDeficit K 1 ≤ Real.pi * invisibleEnergy K / 448 +
      11 * Real.pi * seventhEnergy K / 1344 + 9 * Real.pi * MiddleSpectral.ninthEnergy K / 2240 +
      (Real.pi * isoscelesAmplitude K / 4) *
        Real.sqrt ((2 - Real.sqrt 2) * (1 / 2 - invisibleEnergy K)) := by
  rw [area_deficit_split K hw]
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (invisibleWeight_two_modes K hw) (visibleWeight_le K hw))
    (show 0 ≤ Real.pi / 2 by positivity)
  nlinarith

theorem low_energy_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hG : isoscelesAmplitude K ≤ criticalAmplitude) :
    Real.pi * invisibleEnergy K / 448 + (Real.pi * isoscelesAmplitude K / 4) *
        Real.sqrt ((2 - Real.sqrt 2) * (1 / 2 - invisibleEnergy K)) ≤
      Real.pi * invisibleCap / 448 + amplitudeSlope * isoscelesAmplitude K := by
  have hE := invisibleEnergy_le K hw
  have hG0 := (isoscelesAmplitude_bounds K hw).1
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hscale : Real.sqrt 2 * isoscelesAmplitude K ≤ (1 / 112 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hG hs.le
    have he : Real.sqrt 2 * criticalAmplitude = (1 / 112 : ℝ) := by
      unfold criticalAmplitude
      field_simp [ne_of_gt hs]
    exact h.trans_eq he
  have ht := mul_le_mul_of_nonneg_left (sqrt_energy_tangent hE)
    (show 0 ≤ Real.pi * isoscelesAmplitude K / 4 by positivity)
  have hn := mul_nonneg Real.pi_pos.le (mul_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr hscale))
  unfold amplitudeSlope
  nlinarith

theorem high_energy_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    Real.pi * invisibleEnergy K / 448 + (Real.pi * isoscelesAmplitude K / 4) *
        Real.sqrt ((2 - Real.sqrt 2) * (1 / 2 - invisibleEnergy K)) ≤
      Real.pi / 896 + 7 * Real.pi * (2 - Real.sqrt 2) * isoscelesAmplitude K ^ 2 := by
  let d : ℝ := 2 - Real.sqrt 2
  let y : ℝ := Real.sqrt (d * (1 / 2 - invisibleEnergy K))
  have hd : 0 < d := by
    dsimp [d]
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hrem : 0 ≤ (1 / 2 : ℝ) - invisibleEnergy K := by
    linarith [energy_split_le K hw, visibleEnergy_nonneg K]
  have hy : y ^ 2 = d * (1 / 2 - invisibleEnergy K) := Real.sq_sqrt (mul_nonneg hd.le hrem)
  have hsq := mul_nonneg Real.pi_pos.le (sq_nonneg (y - 56 * d * isoscelesAmplitude K))
  apply (mul_le_mul_left hd).mp
  change d * (Real.pi * invisibleEnergy K / 448 + (Real.pi * isoscelesAmplitude K / 4) * y) ≤
    d * (Real.pi / 896 + 7 * Real.pi * d * isoscelesAmplitude K ^ 2)
  have hid : Real.pi * (y - 56 * d * isoscelesAmplitude K) ^ 2 =
      448 * (d * (Real.pi / 896 + 7 * Real.pi * d * isoscelesAmplitude K ^ 2) -
        d * (Real.pi * invisibleEnergy K / 448 + (Real.pi * isoscelesAmplitude K / 4) * y)) := by
    nlinarith [congrArg (fun q : ℝ => Real.pi * q) hy]
  rw [hid] at hsq
  linarith

theorem aligned_amplitude (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    AspectDescent.seventhAmplitude K = xValue (ActualRecovery.seventhDefect K) := by
  have h := ActualRecovery.seventhDefect_eq K hw
  rw [hphase] at h
  simp only [Complex.neg_re, Complex.ofReal_re] at h
  unfold AspectDescent.seventhAmplitude xValue
  linarith

theorem actual_low (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hG : isoscelesAmplitude K ≤ criticalAmplitude) :
    areaDeficit K 1 ≤ low (ActualRecovery.seventhDefect K) (isoscelesAmplitude K) := by
  have he := two_mode_envelope K hw
  rw [MiddleSpectral.aligned_seventh_energy K hw hphase] at he
  have h9 := Analytic.square_monotone (by positivity) (actual_ninth_le K hw)
  have h9w := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 9 * Real.pi / 2240 by positivity)
  have hweight := low_energy_bound K hw hG
  have h9id : MiddleSpectral.ninthEnergy K = (2 * ‖curvatureComplexCoefficient K 1 9‖) ^ 2 := by
    unfold MiddleSpectral.ninthEnergy curvatureCoefficient
    change 4 * ‖curvatureComplexCoefficient K 1 9‖ ^ 2 = _
    ring
  rw [h9id] at he
  unfold low xValue
  linarith

theorem actual_high (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    areaDeficit K 1 ≤ high (ActualRecovery.seventhDefect K) (isoscelesAmplitude K) := by
  have he := two_mode_envelope K hw
  rw [MiddleSpectral.aligned_seventh_energy K hw hphase] at he
  have h9 := Analytic.square_monotone (by positivity) (actual_ninth_le K hw)
  have h9w := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 9 * Real.pi / 2240 by positivity)
  have hweight := high_energy_bound K hw
  have h9id : MiddleSpectral.ninthEnergy K = (2 * ‖curvatureComplexCoefficient K 1 9‖) ^ 2 := by
    unfold MiddleSpectral.ninthEnergy curvatureCoefficient
    change 4 * ‖curvatureComplexCoefficient K 1 9‖ ^ 2 = _
    ring
  rw [h9id] at he
  unfold high xValue
  linarith

end Linderholm.FarSpectral
