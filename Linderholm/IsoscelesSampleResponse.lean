/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.LocalMassResponse
public import Linderholm.IsoscelesSecondExclusion

/-!
# Actual isosceles sample response to switch masses

The seven positive active samples have Fourier amplitude at most four
times the actual fourteen-sample spread. The genuine projected Green
quadrature bounds the residual response by 4T/5. No assumed response
matrix or reconstructed support function enters these estimates.

-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Linderholm.IsoscelesLocalResponse

open BlochGreen ResidualRecovery Certificate SevenPointConvolution
open SwitchPrimitive DihedralAverage

def multiplier (j : Fin 2) : ℂ := (Real.sqrt 2 : ℂ) *
  (projectedTriangle (residualHarmonic (LocalResponse.residualIndex j))
    (residual_gap_pos (LocalResponse.residualIndex j)).ne'
    (HeptagonIsoCalibration.active - Real.pi / 4) (Real.pi / 4) heptagonL *
      ResidualTrig.phase ((residualHarmonic (LocalResponse.residualIndex j) : ℝ) * heptagonL))

theorem leg_oscillation_eq_numerator (K : ConvexBody) (t : ℝ) :
    isoscelesOscillation K t = Real.sqrt 2 *
      SupportModel.numeratorOscillation (angularSupport K) t (Real.pi / 4) := by
  have hmean : SupportModel.legMean = Real.sqrt 2 * SupportModel.numeratorMean (Real.pi / 4) := by
    unfold SupportModel.legMean SupportModel.numeratorMean
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  unfold isoscelesOscillation SupportModel.numeratorOscillation
  rw [isoscelesLeg_eq_sqrt_two_numerator, SupportTriangles.numerator_eq_supportModel, hmean]
  unfold angularSupport
  ring

theorem shiftedLeg_numerator (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    shiftedLeg (centeredSupport K 1) t = Real.sqrt 2 *
      SupportModel.numeratorOscillation (angularSupport K) (t - Real.pi / 4) (Real.pi / 4) := by
  rw [shiftedLeg_eq K hw, leg_oscillation_eq_numerator]

theorem sampleCoefficient_mul (a : ℝ) (k : Fin 6) (f : Fin 7 → ℝ) :
    sampleCoefficient k (fun j => a * f j) = (a : ℂ) * sampleCoefficient k f := by
  unfold sampleCoefficient
  simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem iso_sample_coefficient (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (k : Fin 6) :
    sampleCoefficient k (isoPlusSamples K) = (Real.sqrt 2 : ℂ) *
      sampleCoefficient k (fun q => SupportModel.numeratorOscillation (angularSupport K)
        ((HeptagonIsoCalibration.active - Real.pi / 4) + sampleShift q) (Real.pi / 4)) := by
  have hf : isoPlusSamples K = fun q => Real.sqrt 2 *
      SupportModel.numeratorOscillation (angularSupport K)
        ((HeptagonIsoCalibration.active - Real.pi / 4) + sampleShift q) (Real.pi / 4) := by
    funext q
    unfold isoPlusSamples
    rw [shiftedLeg_numerator K hw]
    congr 2
    ring
  rw [hf, sampleCoefficient_mul]

theorem plus_sample_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (k : Fin 6) :
    ‖sampleCoefficient k (isoPlusSamples K)‖ ≤ 4 * isoSpread K := by
  have hp := sampleCoefficient_norm_le k (isoPlusSamples K) (isoscelesAmplitude K)
    (fun j => shiftedLeg_le K hw (HeptagonIsoCalibration.active + sampleShift j))
  have hm := sampleMean_le (fun j : Fin 7 =>
    shiftedLeg_le K hw (-HeptagonIsoCalibration.active + sampleShift j))
  change sampleMean (isoMinusSamples K) ≤ isoscelesAmplitude K at hm
  unfold isoSpread isoActiveMean
  linarith

theorem response_constant_le (j : Fin 2) :
    Real.sqrt 2 * (LocalResponse.responseLip j : ℝ) / Real.pi ≤ (4 / 5 : ℝ) := by
  have hs : Real.sqrt (2 : ℝ) ≤ (3 / 2 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  apply (div_le_iff₀ Real.pi_pos).mpr
  fin_cases j <;>
    norm_num [LocalResponse.responseLip, LocalResponse.greenIndex, SwitchPotential.derivativeBound] <;>
    linarith [Real.pi_gt_d6]

theorem actual_sample_error (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : Fin 2) :
    ‖sampleCoefficient (residualSampleIndex (LocalResponse.residualIndex j)) (isoPlusSamples K) -
      multiplier j * SwitchMass.coefficient (SwitchMass.bodyMasses K)
        (residualHarmonic (LocalResponse.residualIndex j) : ℤ)‖ ≤ (4 / 5 : ℝ) * localMoment K := by
  have h := LocalResponse.projected_response_error K hw j
    (HeptagonIsoCalibration.active - Real.pi / 4) (Real.pi / 4)
  have hscaled := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
  have hconstant := mul_le_mul_of_nonneg_right (response_constant_le j) (localMoment_nonneg K hw)
  have he : sampleCoefficient (residualSampleIndex (LocalResponse.residualIndex j)) (isoPlusSamples K) -
      multiplier j * SwitchMass.coefficient (SwitchMass.bodyMasses K)
        (residualHarmonic (LocalResponse.residualIndex j) : ℤ) =
      (Real.sqrt 2 : ℂ) *
        (sampleCoefficient (residualSampleIndex (LocalResponse.residualIndex j))
          (fun q => SupportModel.numeratorOscillation (angularSupport K)
            ((HeptagonIsoCalibration.active - Real.pi / 4) + sampleShift q) (Real.pi / 4)) -
          (projectedTriangle (residualHarmonic (LocalResponse.residualIndex j))
            (residual_gap_pos (LocalResponse.residualIndex j)).ne'
            (HeptagonIsoCalibration.active - Real.pi / 4) (Real.pi / 4) heptagonL *
              ResidualTrig.phase ((residualHarmonic (LocalResponse.residualIndex j) : ℝ) * heptagonL)) *
            SwitchMass.coefficient (SwitchMass.bodyMasses K)
              (residualHarmonic (LocalResponse.residualIndex j) : ℤ)) := by
    rw [iso_sample_coefficient K hw]
    unfold multiplier
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  apply hscaled.trans
  convert hconstant using 1 <;> ring

theorem multiplier_norm (j : Fin 2) :
    ‖multiplier j‖ = Real.sqrt 2 *
      ‖projectedTriangle (residualHarmonic (LocalResponse.residualIndex j))
        (residual_gap_pos (LocalResponse.residualIndex j)).ne'
        (HeptagonIsoCalibration.active - Real.pi / 4) (Real.pi / 4) heptagonL‖ := by
  simp only [multiplier, norm_mul, ResidualRecovery.phase_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]

theorem multiplier_mass_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : Fin 2) :
    ‖multiplier j‖ * SwitchMass.amplitude (SwitchMass.bodyMasses K)
      (residualHarmonic (LocalResponse.residualIndex j) : ℤ) ≤
        (4 / 5 : ℝ) * localMoment K + 4 * isoSpread K := by
  let a := sampleCoefficient (residualSampleIndex (LocalResponse.residualIndex j)) (isoPlusSamples K)
  let b := multiplier j * SwitchMass.coefficient (SwitchMass.bodyMasses K)
    (residualHarmonic (LocalResponse.residualIndex j) : ℤ)
  have ht := norm_add_le a (b - a)
  have heq : a + (b - a) = b := by ring
  rw [heq, norm_sub_rev] at ht
  have he := actual_sample_error K hw j
  have hs := plus_sample_bound K hw (residualSampleIndex (LocalResponse.residualIndex j))
  have hb : ‖b‖ ≤ (4 / 5 : ℝ) * localMoment K + 4 * isoSpread K := by
    dsimp [a, b] at ht
    linarith
  simpa only [b, norm_mul, SwitchMass.amplitude] using hb

end Linderholm.IsoscelesLocalResponse
