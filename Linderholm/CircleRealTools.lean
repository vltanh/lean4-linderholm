/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SupportFourier
public import Linderholm.SeventhHarmonicBound

/-!
# Continuous real lifts and exact absolute character means

The circle lift preserves Fourier coefficients and gives exact absolute
means for nonzero characters and their phase shifts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set AddCircle

namespace Linderholm.CircleRealTools


local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def lift (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) :
    C(OctagonalFourier.Circle, ℝ) where
  toFun := AddCircle.liftIoc (2 * Real.pi) 0 f
  continuous_toFun := AddCircle.liftIoc_zero_continuous
    (by simpa only [zero_add] using (hp 0).symm) hf.continuousOn

theorem lift_coe (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi))
    (t : ℝ) : lift f hf hp (t : OctagonalFourier.Circle) = f t := SupportFourier.liftIoc_of_periodic hp t

theorem lift_coefficient (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi))
    (n : ℤ) : fourierCoeff (fun x : OctagonalFourier.Circle => (lift f hf hp x : ℂ)) n =
      RealFourier.complexCoefficient f n := by
  change fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 (fun t => (f t : ℂ))) n = _
  rw [fourierCoeff_liftIoc_eq]
  simp only [RealFourier.complexCoefficient, zero_add]

theorem exists_real_representative (x : OctagonalFourier.Circle) : ∃ t : ℝ, (t : OctagonalFourier.Circle) = x := by
  obtain ⟨t, _, ht⟩ := by
    simpa only [mem_image] using (AddCircle.coe_image_Ioc_eq (2 * Real.pi) 0) ▸ (mem_univ x)
  exact ⟨t, ht⟩

theorem lift_bound (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi))
    {C : ℝ} (hb : ∀ t, |f t| ≤ C) (x : OctagonalFourier.Circle) : |lift f hf hp x| ≤ C := by
  obtain ⟨t, rfl⟩ := exists_real_representative x
  rw [lift_coe]
  exact hb t

theorem complex_integrable_of_bound {f : OctagonalFourier.Circle → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) : Integrable (fun x => (f x : ℂ)) haarAddCircle := by
  apply Integrable.of_bound (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable C
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb x

theorem real_integral_eq_interval (f : OctagonalFourier.Circle → ℝ)
    (hf : Integrable (fun x => (f x : ℂ)) haarAddCircle) :
    (∫ x : OctagonalFourier.Circle, f x ∂haarAddCircle) =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, f (t : OctagonalFourier.Circle) := by
  have h := fourierCoeff_eq_intervalIntegral (fun x : OctagonalFourier.Circle => (f x : ℂ)) 0 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, zero_add] at h
  rw [intervalIntegral.integral_ofReal] at h
  have hr := congrArg Complex.re h
  rw [← RCLike.re_eq_complex_re, ← integral_re hf] at hr
  simpa only [Complex.ofReal_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_im, mul_zero, sub_zero, one_div, RCLike.re_eq_complex_re] using hr

theorem integral_abs_cos_int (n : ℤ) (hn : n ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, |Real.cos ((n : ℝ) * t)|) = 4 := by
  have hp : Function.Periodic (fun t : ℝ => |Real.cos t|) (2 * Real.pi) := by
    intro t
    simp [Real.cos_add_two_pi]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => |Real.cos t|) volume a b :=
    fun a b => Real.continuous_cos.abs.intervalIntegrable a b
  have hperiod := hp.intervalIntegral_add_zsmul_eq n 0 hi
  have hscale := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (n : ℝ))
    (fun t : ℝ => |Real.cos t|) (by exact_mod_cast hn)
  have he : (∫ t in (0 : ℝ)..(n : ℝ) * (2 * Real.pi), |Real.cos t|) = (n : ℝ) * 4 := by
    simpa only [zero_add, zsmul_eq_mul, smul_eq_mul, PositiveMoments.integral_abs_cos] using hperiod
  rw [mul_zero, he] at hscale
  simp only [smul_eq_mul] at hscale
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simpa [hnr] using hscale

theorem character_abs_mean (n : ℤ) (hn : n ≠ 0) :
    (∫ x : OctagonalFourier.Circle, |(fourier n x).re| ∂haarAddCircle) = 2 / Real.pi := by
  have hi := complex_integrable_of_bound (PositiveMoments.realCharacter_measurable n).abs
    (fun x => by simpa only [abs_abs] using PositiveMoments.realCharacter_abs_le_one n x)
  change (∫ x : OctagonalFourier.Circle, |PositiveMoments.realCharacter n x| ∂haarAddCircle) = _
  rw [real_integral_eq_interval _ hi]
  simp_rw [PositiveMoments.realCharacter_coe, integral_abs_cos_int n hn]
  field_simp [Real.pi_ne_zero] <;> norm_num

def phaseShift (n : ℤ) (z : ℂ) : OctagonalFourier.Circle := ((Complex.arg z / (n : ℝ) : ℝ) : OctagonalFourier.Circle)

theorem phaseShift_character (n : ℤ) (hn : n ≠ 0) (z : ℂ) (hz : ‖z‖ = 1) :
    fourier n (phaseShift n z) = z := by
  rw [phaseShift, PositiveMoments.fourier_real]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [show (n : ℝ) * (Complex.arg z / (n : ℝ)) = Complex.arg z by field_simp [hnr]]
  have hr := Complex.norm_mul_cos_arg z
  have hi := Complex.norm_mul_sin_arg z
  rw [hz, one_mul] at hr hi
  apply Complex.ext <;> simp [hr, hi]

theorem phased_abs_integrable (n : ℤ) (z : ℂ) :
    Integrable (fun x : OctagonalFourier.Circle => |(z * fourier n x).re|) haarAddCircle := by
  have hc : Continuous (fun x : OctagonalFourier.Circle => |(z * fourier n x).re|) :=
    (Complex.continuous_re.comp (continuous_const.mul (fourier n).continuous)).abs
  apply Integrable.of_bound hc.aestronglyMeasurable ‖z‖
  exact Filter.Eventually.of_forall fun x => by
    simp only [Real.norm_eq_abs, abs_abs]
    simpa only [norm_mul, JointHarmonicIntegration.character_norm, mul_one] using
      Complex.abs_re_le_norm (z * fourier n x)

theorem phased_abs_mean (n : ℤ) (hn : n ≠ 0) (z : ℂ) (hz : ‖z‖ = 1) :
    (∫ x : OctagonalFourier.Circle, |(z * fourier n x).re| ∂haarAddCircle) = 2 / Real.pi := by
  have he : (fun x : OctagonalFourier.Circle => |(z * fourier n x).re|) =
      fun x => |(fourier n (x + phaseShift n z)).re| := by
    funext x
    rw [OctagonalFourier.character_add, phaseShift_character n hn z hz, mul_comm]
  rw [he, integral_add_right_eq_self (fun x : OctagonalFourier.Circle => |(fourier n x).re|)
    (phaseShift n z), character_abs_mean n hn]

end Linderholm.CircleRealTools
