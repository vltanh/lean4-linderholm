module

public import Linderholm.PrimitiveWeakDerivative

@[expose] public section

/-!
# Actual translation and phase constraints on the switch masses

The first atomic amplitude is controlled by closure of the actual body;
the seventh is controlled by actual phase alignment.  Both follow from
the proved weak derivative identity and the actual primitive moment.

-/

noncomputable section

namespace Linderholm.SwitchPrimitive

open Set MeasureTheory
open scoped BigOperators ComplexConjugate
open RealFourier FourierPrimitiveEnergy

def residualCoefficient (K : ConvexBody) (n : ℤ) : ℂ :=
  Complex.I * (n : ℂ) * harmonic (primitive K) n

theorem primitive_coefficient_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℤ) : ‖harmonic (primitive K) n‖ ≤ localMoment K / Real.pi := by
  simpa only [primitive_l1 K hw] using harmonic_norm_le_l1 (primitive K) n

theorem residual_coefficient_norm (K : ConvexBody) (n : ℤ) :
    ‖residualCoefficient K n‖ = |(n : ℝ)| * ‖harmonic (primitive K) n‖ := by
  simp only [residualCoefficient, norm_mul, Complex.norm_I, one_mul,
    ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

theorem residual_coefficient_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℤ) : ‖residualCoefficient K n‖ ≤ |(n : ℝ)| * localMoment K / Real.pi := by
  rw [residual_coefficient_norm]
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
    (primitive_coefficient_bound K hw n) (abs_nonneg _)

theorem residual_energy_eq (K : ConvexBody) : residualEnergy K = (Real.pi / 2) *
    ∑' k : ℕ, ‖residualCoefficient K ((2 * k + 3 : ℕ) : ℤ)‖ ^ 2 /
      ((2 * (k : ℝ) + 3) ^ 2 - 1) := by
  unfold residualEnergy derivativeEnergy
  congr 1
  apply tsum_congr
  intro k
  rw [residual_coefficient_norm, mul_pow, sq_abs]
  norm_num [square, frequency, denominator]

theorem residual_energy_terms_summable (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) : Summable (fun k : ℕ =>
      ‖residualCoefficient K ((2 * k + 3 : ℕ) : ℤ)‖ ^ 2 /
        ((2 * (k : ℝ) + 3) ^ 2 - 1)) := by
  convert derivative_terms_summable (primitive_measurable K hw) (primitive_abs_le K hw) using 1
  funext k
  rw [residual_coefficient_norm, mul_pow, sq_abs]
  norm_num [square, frequency, denominator]

theorem deviation_first_harmonic (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    harmonic (ActualRecovery.deviation K) 1 = 0 := by
  rw [FourierPrimitiveEnergy.harmonic, CurvaturePerturbationEnergy.complexCoefficient_congr_ae
    (CurvaturePerturbationEnergy.deviation_eq_difference_ae K),
    CurvaturePerturbationEnergy.curvatureDifference_first K hw, mul_zero]

theorem actual_first_mass_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 ≤ localMoment K / Real.pi := by
  have h := actual_harmonic_split K hw 1 (by norm_num)
  rw [deviation_first_harmonic K hw] at h
  have he : SwitchMass.coefficient (SwitchMass.bodyMasses K) 1 =
      -Complex.I * harmonic (primitive K) 1 := by
    norm_num only [Int.cast_one, mul_one] at h
    linear_combination -h
  unfold SwitchMass.amplitude
  rw [he, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact primitive_coefficient_bound K hw 1

theorem coefficient_reflection {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi)) (he : ∀ t, f (-t) = f t) (n : ℤ) :
    complexCoefficient f (-n) = complexCoefficient f n := by
  have hg : Function.Periodic (fun t => kernel n t * (f t : ℂ)) (2 * Real.pi) := by
    intro t
    change kernel n (t + 2 * Real.pi) * (f (t + 2 * Real.pi) : ℂ) = kernel n t * (f t : ℂ)
    rw [kernel_periodic n t, hp t]
  have hker (t : ℝ) : kernel (-n) t = kernel n (-t) := by
    unfold kernel
    congr 2
    push_cast
    ring
  rw [complexCoefficient_integral, complexCoefficient_integral]
  congr 1
  have hprod (t : ℝ) : kernel (-n) t * (f t : ℂ) = kernel n (-t) * (f (-t) : ℂ) := by
    rw [hker, he]
  simp_rw [hprod]
  rw [intervalIntegral.integral_comp_neg (f := fun t => kernel n t * (f t : ℂ)), neg_zero]
  have hs := hg.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  simpa only [neg_add_cancel, zero_add] using hs

theorem reference_coefficient_im (n : ℤ) :
    (complexCoefficient ActualRecovery.referenceStep n).im = 0 := by
  have he (t : ℝ) : ActualRecovery.referenceStep (-t) = ActualRecovery.referenceStep t := by
    simp only [ActualRecovery.referenceStep, mul_neg, Real.cos_neg]
  have h := congrArg Complex.im
    (coefficient_reflection ActualRecovery.referenceStep_full_periodic he n)
  rw [complexCoefficient_neg_index] at h
  simp only [Complex.conj_im] at h
  linarith

theorem deviation_seventh_im (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    (harmonic (ActualRecovery.deviation K) 7).im = 0 := by
  have hK : (complexCoefficient (centeredCurvature K 1) 7).im = 0 := by
    have h := congrArg Complex.im hphase
    simpa only [curvatureComplexCoefficient_eq, Complex.neg_im, Complex.ofReal_im, neg_zero] using h
  unfold FourierPrimitiveEnergy.harmonic ActualRecovery.deviation
  rw [complexCoefficient_sub (centeredCurvature_measurable K 1)
      (centeredCurvature_abs_le K hw) ActualRecovery.referenceStep_measurable
      (fun θ => (ActualRecovery.referenceStep_abs θ).le)]
  norm_num [Complex.mul_im, Complex.sub_im, hK, reference_coefficient_im]

theorem complex_norm_of_re_zero {z : ℂ} (hz : z.re = 0) : ‖z‖ = |z.im| := by
  have he : z = Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
  calc
    ‖z‖ = ‖Complex.I * (z.im : ℂ)‖ := congrArg norm he
    _ = |z.im| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem actual_seventh_mass_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 7 ≤ 7 * localMoment K / Real.pi := by
  have h := congrArg Complex.im (actual_harmonic_split K hw 7 (by norm_num))
  rw [deviation_seventh_im K hw hphase] at h
  norm_num [Complex.add_im, Complex.mul_im, Complex.mul_re] at h
  have he : (SwitchMass.coefficient (SwitchMass.bodyMasses K) 7).im =
      -7 * (harmonic (primitive K) 7).re := by linarith
  unfold SwitchMass.amplitude
  rw [complex_norm_of_re_zero (SwitchMass.coefficient_seven_re _), he, abs_mul]
  norm_num only [abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (7 : ℝ))]
  calc
    7 * |(harmonic (primitive K) 7).re| ≤ 7 * ‖harmonic (primitive K) 7‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 7 * (localMoment K / Real.pi) :=
      mul_le_mul_of_nonneg_left (primitive_coefficient_bound K hw 7) (by norm_num)
    _ = _ := by ring

end Linderholm.SwitchPrimitive
