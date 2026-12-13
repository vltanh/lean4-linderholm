/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.AspectDescent
public import Linderholm.AspectCosineTest
public import Linderholm.VisibleCoefficients

/-!
# The actual aspect derivative and its two Fourier coefficients

One ordinary integration by parts identifies the derivative multiplier.
The seventh coefficient is exactly one sixth of the curvature amplitude;
the twenty-first is controlled by the sharp visible coefficient bound.
The exact dual test then supplies the derivative used by geometric descent.

-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Linderholm.AspectDescent

open RealFourier CircleRealTools

def seventhAmplitude (K : ConvexBody) : ℝ := 2 * ‖curvatureComplexCoefficient K 1 7‖
def alphaZero : ℝ := Real.pi / (12 * AspectCosineTest.massConstant)
def kappa : ℝ := (110 / (7 * AspectCosineTest.massConstant)) * (1 - 1 / Real.sqrt 2)
def guaranteedDerivative (K : ConvexBody) : ℝ :=
  max (alphaZero * seventhAmplitude K - kappa * isoscelesAmplitude K) 0

theorem derivative_cosCoefficient (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℕ) : cosCoefficient (deriv (angularSupport K)) n =
      (n : ℝ) * sinCoefficient (angularSupport K) n := by
  have hcos : AbsolutelyContinuousOnInterval (cosWave n) 0 (2 * Real.pi) :=
    (cosWave_contDiff n).contDiffOn.absolutelyContinuousOnInterval
  have h := hcos.integral_mul_deriv_eq_deriv_mul
    (angularSupport_absolutelyContinuous K hw 0 (2 * Real.pi))
  have hp : angularSupport K (2 * Real.pi) = angularSupport K 0 := by
    simpa only [zero_add] using angularSupport_periodic K 0
  rw [cosWave_period_end, hp, show cosWave n 0 = 1 by simp [cosWave],
    cosWave_deriv] at h
  have he : (fun t => (-(n : ℝ) * sinWave n t) * angularSupport K t) =
      fun t => -(n : ℝ) * (angularSupport K t * sinWave n t) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_const_mul] at h
  have hleft : (∫ t in (0 : ℝ)..2 * Real.pi,
      deriv (angularSupport K) t * cosWave n t) =
      (n : ℝ) * ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * sinWave n t := by
    simpa only [mul_comm, one_mul, sub_self, zero_sub, neg_mul, neg_neg] using h
  unfold cosCoefficient sinCoefficient
  rw [hleft]
  ring

theorem derivative_sinCoefficient (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℕ) : sinCoefficient (deriv (angularSupport K)) n =
      -(n : ℝ) * cosCoefficient (angularSupport K) n := by
  have hsin : AbsolutelyContinuousOnInterval (sinWave n) 0 (2 * Real.pi) :=
    (sinWave_contDiff n).contDiffOn.absolutelyContinuousOnInterval
  have h := hsin.integral_mul_deriv_eq_deriv_mul
    (angularSupport_absolutelyContinuous K hw 0 (2 * Real.pi))
  rw [sinWave_period_end, show sinWave n 0 = 0 by simp [sinWave], sinWave_deriv] at h
  have he : (fun t => ((n : ℝ) * cosWave n t) * angularSupport K t) =
      fun t => (n : ℝ) * (angularSupport K t * cosWave n t) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_const_mul] at h
  have hleft : (∫ t in (0 : ℝ)..2 * Real.pi,
      deriv (angularSupport K) t * sinWave n t) =
      -(n : ℝ) * ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * cosWave n t := by
    simpa only [mul_comm, zero_mul, sub_self, zero_sub, neg_mul] using h
  unfold cosCoefficient sinCoefficient
  rw [hleft]
  ring

theorem derivative_coefficient (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℕ) : complexCoefficient (deriv (angularSupport K)) (n : ℤ) =
      (Complex.I * (n : ℂ)) * complexCoefficient (angularSupport K) (n : ℤ) := by
  obtain ⟨t, ht⟩ := periodic_abs_maximum (angularSupport_continuous_deriv K hw)
    (angularSupport_deriv_periodic K hw) (by positivity)
  rw [complexCoefficient_nat (angularSupport_continuous_deriv K hw).measurable ht,
    complexCoefficient_nat (angularSupport_continuous K).measurable (angularSupport_abs_le K hw),
    derivative_cosCoefficient K hw, derivative_sinCoefficient K hw]
  push_cast
  ring_nf
  simp [Complex.I_sq] <;> ring

theorem kernel_nat_mul (n : ℤ) (t : ℝ) (k : ℕ) :
    kernel n ((k : ℝ) * t) = kernel n t ^ k := by
  induction k with
  | zero => simp [kernel]
  | succ k hk =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, kernel_add, hk, pow_succ]

theorem J_coefficient (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (n : ℕ) :
    complexCoefficient (J K) (n : ℤ) =
      ((Complex.I * (n : ℂ)) * kernel (n : ℤ) (-(Real.pi / 4)) -
        (Real.sqrt 2 / 2 : ℂ) *
          (kernel (n : ℤ) (-(Real.pi / 4)) ^ 4 - kernel (n : ℤ) (-(Real.pi / 4)) ^ 6)) *
        complexCoefficient (angularSupport K) (n : ℤ) := by
  have hf := angularSupport_continuous K
  have hd := angularSupport_continuous_deriv K hw
  have he : J K = fun t => deriv (angularSupport K) (t + Real.pi / 4) -
      (Real.sqrt 2 / 2) * (angularSupport K (t + Real.pi) - angularSupport K (t + 3 * Real.pi / 2)) := by
    funext t
    simp only [J, numeratorDerivative, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hd' : Continuous (fun t : ℝ => deriv (angularSupport K) (t + Real.pi / 4)) :=
    hd.comp (continuous_id.add continuous_const)
  have hπ : Continuous (fun t : ℝ => angularSupport K (t + Real.pi)) :=
    hf.comp (continuous_id.add continuous_const)
  have h₃ : Continuous (fun t : ℝ => angularSupport K (t + 3 * Real.pi / 2)) :=
    hf.comp (continuous_id.add continuous_const)
  have hscaled : Continuous (fun t : ℝ =>
      (Real.sqrt 2 / 2) * (angularSupport K (t + Real.pi) - angularSupport K (t + 3 * Real.pi / 2))) :=
    (hπ.sub h₃).const_mul _
  rw [he, complexCoefficient_sub_of_continuous hd' hscaled,
    complexCoefficient_const_mul, complexCoefficient_sub_of_continuous hπ h₃,
    complexCoefficient_shift _ (angularSupport_deriv_periodic K hw),
    complexCoefficient_shift _ (angularSupport_periodic K),
    complexCoefficient_shift _ (angularSupport_periodic K), derivative_coefficient K hw]
  have h4 : kernel (n : ℤ) (-Real.pi) = kernel (n : ℤ) (-(Real.pi / 4)) ^ 4 := by
    convert kernel_nat_mul (n : ℤ) (-(Real.pi / 4)) 4 using 1 <;> norm_num <;> ring
  have h6 : kernel (n : ℤ) (-(3 * Real.pi / 2)) = kernel (n : ℤ) (-(Real.pi / 4)) ^ 6 := by
    convert kernel_nat_mul (n : ℤ) (-(Real.pi / 4)) 6 using 1 <;> norm_num <;> ring
  rw [h4, h6, Complex.real_smul]
  push_cast
  ring

theorem support_coefficient_eq_centered (K : ConvexBody) {n : ℤ} (hn : n ≠ 0) :
    complexCoefficient (angularSupport K) n = complexCoefficient (centeredSupport K 1) n := by
  unfold centeredSupport
  rw [complexCoefficient_sub_of_continuous (angularSupport_continuous K) continuous_const,
    complexCoefficient_const, if_neg hn, sub_zero]

theorem seventh_step_character :
    fourier 7 OctagonalFourier.step = (⟨Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ : ℂ) := by
  have h := OctagonalFourier.weight_formula (7 : Fin 8)
  change fourier (-1) ((7 : ℕ) • OctagonalFourier.step) = _ at h
  rw [fourier_neg] at h
  have hh := congrArg conj h
  rw [Complex.conj_conj] at hh
  rw [fourier_apply] at hh ⊢
  rw [one_zsmul] at hh
  rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl, natCast_zsmul]
  apply Complex.ext
  · simpa [OctagonalFourier.weightRe, OctagonalFourier.weightIm] using congrArg Complex.re hh
  · simpa [OctagonalFourier.weightRe, OctagonalFourier.weightIm, neg_div] using congrArg Complex.im hh

theorem twentyfirst_step_character :
    fourier 21 OctagonalFourier.step = (⟨-Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ : ℂ) := by
  have h5 : fourier 5 OctagonalFourier.step = (⟨-Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ : ℂ) := by
    have h := OctagonalFourier.weight_formula (5 : Fin 8)
    change fourier (-1) ((5 : ℕ) • OctagonalFourier.step) = _ at h
    rw [fourier_neg] at h
    have hh := congrArg conj h
    rw [Complex.conj_conj] at hh
    rw [fourier_apply] at hh ⊢
    rw [one_zsmul] at hh
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, natCast_zsmul]
    apply Complex.ext
    · simpa [OctagonalFourier.weightRe, OctagonalFourier.weightIm, neg_div] using congrArg Complex.re hh
    · simpa [OctagonalFourier.weightRe, OctagonalFourier.weightIm, neg_div] using congrArg Complex.im hh
  have hreduce : (21 : ℤ) • OctagonalFourier.step = (5 : ℤ) • OctagonalFourier.step := by
    rw [show (21 : ℤ) = 2 * 8 + 5 by norm_num, add_zsmul, mul_zsmul,
      OctagonalFourier.eight_step, smul_zero, zero_add]
  have hchar : fourier 21 OctagonalFourier.step = fourier 5 OctagonalFourier.step := by
    simp only [fourier_apply, hreduce]
  exact hchar.trans h5

theorem seventh_multiplier :
    (Complex.I * 7) * (⟨Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ : ℂ) -
      (Real.sqrt 2 / 2 : ℂ) *
        ((⟨Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ : ℂ) ^ 4 -
          (⟨Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ : ℂ) ^ 6) =
      (⟨4 * Real.sqrt 2, 4 * Real.sqrt 2⟩ : ℂ) := by
  let z : ℂ := ⟨Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩
  have hz : z ^ 2 = -Complex.I := by
    apply Complex.ext <;> norm_num [z, pow_two, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  change (Complex.I * 7) * z - (Real.sqrt 2 / 2 : ℂ) * (z ^ 4 - z ^ 6) = _
  rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, show z ^ 6 = (z ^ 2) ^ 3 by ring, hz]
  apply Complex.ext <;> norm_num [z, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

theorem twentyfirst_multiplier :
    (Complex.I * 21) * (⟨-Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ : ℂ) -
      (Real.sqrt 2 / 2 : ℂ) *
        ((⟨-Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ : ℂ) ^ 4 -
          (⟨-Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ : ℂ) ^ 6) =
      (⟨11 * Real.sqrt 2, -11 * Real.sqrt 2⟩ : ℂ) := by
  let z : ℂ := ⟨-Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩
  have hz : z ^ 2 = Complex.I := by
    apply Complex.ext <;> norm_num [z, pow_two, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  change (Complex.I * 21) * z - (Real.sqrt 2 / 2 : ℂ) * (z ^ 4 - z ^ 6) = _
  rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, show z ^ 6 = (z ^ 2) ^ 3 by ring, hz]
  apply Complex.ext <;> norm_num [z, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

theorem J_seventh_norm (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    2 * ‖complexCoefficient (J K) 7‖ = seventhAmplitude K / 6 := by
  have hJ := J_coefficient K hw 7
  norm_num only [Nat.cast_ofNat] at hJ
  rw [VisibleSupport.kernel_step, seventh_step_character, seventh_multiplier,
    support_coefficient_eq_centered K (by norm_num)] at hJ
  have hmult : ‖(⟨4 * Real.sqrt 2, 4 * Real.sqrt 2⟩ : ℂ)‖ = 8 := by
    have hsq : ‖(⟨4 * Real.sqrt 2, 4 * Real.sqrt 2⟩ : ℂ)‖ ^ 2 = 64 := by
      rw [← Complex.normSq_eq_norm_sq]
      norm_num [Complex.normSq_apply]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [norm_nonneg (⟨4 * Real.sqrt 2, 4 * Real.sqrt 2⟩ : ℂ)]
  have hr := congrArg norm (centered_curvature_coefficient K hw 7)
  norm_num [norm_smul, Real.norm_eq_abs] at hr
  rw [hJ, norm_mul, hmult]
  unfold seventhAmplitude
  rw [curvatureComplexCoefficient_eq]
  linarith

theorem J_twentyfirst_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    2 * ‖complexCoefficient (J K) 21‖ ≤
      (88 * (Real.sqrt 2 - 1) / (Real.pi * Real.sqrt 2)) * isoscelesAmplitude K := by
  have hJ := J_coefficient K hw 21
  norm_num only [Nat.cast_ofNat] at hJ
  rw [VisibleSupport.kernel_step, twentyfirst_step_character, twentyfirst_multiplier,
    support_coefficient_eq_centered K (by norm_num)] at hJ
  have hmult : ‖(⟨11 * Real.sqrt 2, -11 * Real.sqrt 2⟩ : ℂ)‖ = 22 := by
    have hsq : ‖(⟨11 * Real.sqrt 2, -11 * Real.sqrt 2⟩ : ℂ)‖ ^ 2 = 484 := by
      rw [← Complex.normSq_eq_norm_sq]
      norm_num [Complex.normSq_apply]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [norm_nonneg (⟨11 * Real.sqrt 2, -11 * Real.sqrt 2⟩ : ℂ)]
  have hsq := VisibleSupport.oscillation_visible_coefficient_norm_sq K hw (-3)
  norm_num [complexCoefficient_neg_index, Complex.norm_conj] at hsq
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hg : ‖complexCoefficient (isoscelesOscillation K) 21‖ =
      2 * Real.sqrt 2 * ‖complexCoefficient (centeredSupport K 1) 21‖ := by
    have he : (2 * Real.sqrt 2 * ‖complexCoefficient (centeredSupport K 1) 21‖) ^ 2 =
        8 * ‖complexCoefficient (centeredSupport K 1) 21‖ ^ 2 := by
      ring_nf
      rw [hs2]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans he.symm)
  have hbound := VisibleCoefficients.actual_oscillation_coefficient_le K hw (-3)
  norm_num [complexCoefficient_neg_index, Complex.norm_conj] at hbound
  rw [hg] at hbound
  rw [hJ, norm_mul, hmult]
  apply le_of_mul_le_mul_left _ hs
  have hid : Real.sqrt 2 * ((88 * (Real.sqrt 2 - 1) / (Real.pi * Real.sqrt 2)) *
      isoscelesAmplitude K) = 88 * (Real.sqrt 2 - 1) * isoscelesAmplitude K / Real.pi := by
    field_simp [Real.pi_ne_zero, ne_of_gt hs]
  rw [hid]
  convert mul_le_mul_of_nonneg_right hbound (show 0 ≤ (11 : ℝ) by norm_num) using 1 <;> ring

theorem derivative_lower_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    guaranteedDerivative K ≤ derivativeAmplitude K := by
  let f := CircleRealTools.lift (J K) (J_continuous K hw) (J_periodic K hw)
  have htest := AspectCosineTest.seventh_le_test f f.continuous.measurable
    (lift_bound _ _ _ (derivativeAmplitude_spec K hw).1)
  simp only [f, lift_coefficient, J_seventh_norm K hw] at htest
  have h₂₁ := mul_le_mul_of_nonneg_left (J_twentyfirst_le K hw)
    (show 0 ≤ AspectCosineTest.lambda by norm_num [AspectCosineTest.lambda])
  have hraw : seventhAmplitude K / 6 - AspectCosineTest.lambda *
      ((88 * (Real.sqrt 2 - 1) / (Real.pi * Real.sqrt 2)) * isoscelesAmplitude K) ≤
      (2 * AspectCosineTest.massConstant / Real.pi) * derivativeAmplitude K := by linarith
  have hden : 0 < 2 * AspectCosineTest.massConstant / Real.pi :=
    div_pos (mul_pos (by norm_num) AspectCosineTest.massConstant_pos) Real.pi_pos
  have hdiv := (div_le_iff₀ hden).mpr (hraw.trans_eq (mul_comm _ _))
  have he : (seventhAmplitude K / 6 - AspectCosineTest.lambda *
      ((88 * (Real.sqrt 2 - 1) / (Real.pi * Real.sqrt 2)) * isoscelesAmplitude K)) /
        (2 * AspectCosineTest.massConstant / Real.pi) =
      alphaZero * seventhAmplitude K - kappa * isoscelesAmplitude K := by
    unfold alphaZero kappa AspectCosineTest.lambda
    field_simp [Real.pi_ne_zero, ne_of_gt AspectCosineTest.massConstant_pos,
      ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    <;> ring
  rw [he] at hdiv
  have hM : 0 ≤ derivativeAmplitude K := (abs_nonneg _).trans ((derivativeAmplitude_spec K hw).1 0)
  exact max_le hdiv hM

/-- The exact aspect descent with its Fourier input fully discharged for
the actual body. -/
theorem actual_aspect_descent (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ∃ T : RightTriangle, T.Contains K.carrier ∧
      T.area ≤ (mean - guaranteedDerivative K ^ 2 / (2 * length)) ^ 2 :=
  exists_triangle_of_derivative K hw (le_max_right _ _) (derivative_lower_bound K hw)

theorem actual_aspect_comparison (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {c : ℝ} (hcomp : RightExtremal K c) :
    c * K.area ≤ (mean - guaranteedDerivative K ^ 2 / (2 * length)) ^ 2 := by
  obtain ⟨T, hT, harea⟩ := actual_aspect_descent K hw
  exact (hcomp T hT).trans harea

end Linderholm.AspectDescent
