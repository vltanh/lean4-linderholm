/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.PositiveMoments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Identification of the positive moments with curvature harmonics

The square-root Gram bound is connected to the actual ninth, fifth, third,
and eleventh curvature coefficients. The vanishing low modes of |cos 7t|
follow from its short period, with an exact character multiplier argument.
No prescribed Fourier table or matrix-positivity hypothesis is used.

-/

@[expose] public section
noncomputable section

open MeasureTheory AddCircle Set
open scoped ComplexConjugate

namespace Linderholm.PositiveMoments

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def realCharacter (n : ℤ) (x : Circle) : ℝ := (fourier n x).re

theorem fourier_real (n : ℤ) (t : ℝ) :
    fourier n (t : Circle) =
      (Real.cos ((n : ℝ) * t) : ℂ) +
        (Real.sin ((n : ℝ) * t) : ℂ) * Complex.I := by
  rw [fourier_coe_apply]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) /
      (2 * Real.pi : ℝ) = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hp]
    <;> ring
  rw [he, Complex.exp_mul_I]
  simp

theorem realCharacter_coe (n : ℤ) (t : ℝ) :
    realCharacter n (t : Circle) = Real.cos ((n : ℝ) * t) := by
  unfold realCharacter
  rw [fourier_real]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem realCharacter_measurable (n : ℤ) : Measurable (realCharacter n) :=
  Complex.continuous_re.measurable.comp (fourier n).continuous.measurable

theorem realCharacter_abs_le_one (n : ℤ) (x : Circle) :
    |realCharacter n x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (_root_.Circle.norm_coe _)

theorem realCharacter_complex (n : ℤ) (x : Circle) :
    (realCharacter n x : ℂ) = (fourier n x + fourier (-n) x) / 2 := by
  rw [fourier_neg]
  apply Complex.ext <;> simp [realCharacter] <;> ring

theorem bounded_integrable {f : Circle → ℂ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f haarAddCircle := by
  exact memLp_one_iff_integrable.mp
    (MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC))

theorem coefficient_add {a b : Circle → ℝ}
    (ha : Integrable (fun x => (a x : ℂ)) haarAddCircle)
    (hb : Integrable (fun x => (b x : ℂ)) haarAddCircle) (n : ℤ) :
    coefficient (fun x => a x + b x) n = coefficient a n + coefficient b n := by
  simp only [coefficient, Complex.ofReal_add]
  exact congrFun (fourierCoeff.add ha hb) n

theorem coefficient_const_mul (a : Circle → ℝ) (c : ℝ) (n : ℤ) :
    coefficient (fun x => c * a x) n = (c : ℂ) * coefficient a n := by
  simpa [coefficient, Complex.ofReal_mul] using
    fourierCoeff.const_mul (fun x => (a x : ℂ)) (c : ℂ) n

theorem coefficient_character_mul (f : Circle → ℂ) (m n : ℤ) :
    fourierCoeff (fun x => fourier m x * f x) n = fourierCoeff f (n - m) := by
  simp only [fourierCoeff, smul_eq_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change fourier (-n) x * (fourier m x * f x) = fourier (-(n - m)) x * f x
    rw [← mul_assoc, ← fourier_add]
    have hi : -n + m = -(n - m) := by ring
    rw [hi]

theorem coefficient_realCharacter_mul {r : Circle → ℝ}
    (hr : Integrable (fun x => (r x : ℂ)) haarAddCircle) (m n : ℤ) :
    coefficient (fun x => r x * realCharacter m x) n =
      (coefficient r (n - m) + coefficient r (n + m)) / 2 := by
  have hfun : (fun x => ((r x * realCharacter m x : ℝ) : ℂ)) =
      fun x => (1 / 2 : ℂ) *
        (fourier m x * (r x : ℂ) + fourier (-m) x * (r x : ℂ)) := by
    funext x
    rw [Complex.ofReal_mul, realCharacter_complex]
    ring
  change fourierCoeff _ n = _
  rw [hfun, fourierCoeff.const_mul]
  have hsum := congrFun (fourierCoeff.add
    (show Integrable (fun x => fourier m x * (r x : ℂ)) haarAddCircle from
      hr.fourier_smul m)
    (show Integrable (fun x => fourier (-m) x * (r x : ℂ)) haarAddCircle from
      hr.fourier_smul (-m))) n
  change fourierCoeff (fun x => fourier m x * (r x : ℂ) + fourier (-m) x * (r x : ℂ)) n =
    fourierCoeff (fun x => fourier m x * (r x : ℂ)) n +
      fourierCoeff (fun x => fourier (-m) x * (r x : ℂ)) n at hsum
  rw [hsum, coefficient_character_mul, coefficient_character_mul]
  simp only [sub_neg_eq_add, coefficient]
  ring

def heptagonStep : Circle := ((Real.pi / 7 : ℝ) : Circle)

theorem seventh_character_step : fourier 7 heptagonStep = (-1 : ℂ) := by
  rw [heptagonStep, fourier_real]
  norm_num [show (7 : ℝ) * (Real.pi / 7) = Real.pi by ring]

theorem abs_seventh_period (x : Circle) :
    |realCharacter 7 (x + heptagonStep)| = |realCharacter 7 x| := by
  rw [realCharacter, OctagonalFourier.character_add, seventh_character_step]
  simp [realCharacter]

theorem character_step_ne_one (n : ℤ) (hn0 : 0 < n) (hn7 : n < 7) :
    fourier n heptagonStep ≠ 1 := by
  have hn0' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hn7' : (n : ℝ) < 7 := by exact_mod_cast hn7
  have hsin : 0 < Real.sin ((n : ℝ) * (Real.pi / 7)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  intro he
  have hi := congrArg Complex.im he
  rw [heptagonStep, fourier_real] at hi
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
    add_zero, zero_add, Complex.one_im] at hi
  linarith

/-- Short-period invariance kills all the relevant low even harmonics. -/
theorem abs_seventh_low_coefficient (n : ℤ) (hn0 : 0 < n) (hn7 : n < 7) :
    coefficient (fun x => |realCharacter 7 x|) n = 0 := by
  have hshift : (fun x : Circle => ((|realCharacter 7 (x + heptagonStep)| : ℝ) : ℂ)) =
      fun x : Circle => ((|realCharacter 7 x| : ℝ) : ℂ) := by
    funext x
    rw [abs_seventh_period]
  have h := OctagonalFourier.coefficient_shift
    (fun x => ((|realCharacter 7 x| : ℝ) : ℂ)) n heptagonStep
  rw [hshift] at h
  have he : (fourier n heptagonStep - 1) *
      coefficient (fun x => |realCharacter 7 x|) n = 0 := by
    change coefficient (fun x => |realCharacter 7 x|) n =
      fourier n heptagonStep * coefficient (fun x => |realCharacter 7 x|) n at h
    linear_combination -h
  exact (mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (character_step_ne_one n hn0 hn7))

theorem integral_abs_cos :
    (∫ t in (0 : ℝ)..2 * Real.pi, |Real.cos t|) = 4 := by
  have hp : Function.Periodic (fun t : ℝ => |Real.cos t|) Real.pi := by
    intro t
    simp [Real.cos_add_pi]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => |Real.cos t|) volume a b :=
    fun a b => Real.continuous_cos.abs.intervalIntegrable a b
  have hbase : (∫ t in -(Real.pi / 2)..Real.pi / 2, |Real.cos t|) = 2 := by
    have he : (∫ t in -(Real.pi / 2)..Real.pi / 2, |Real.cos t|) =
        ∫ t in -(Real.pi / 2)..Real.pi / 2, Real.cos t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (show -(Real.pi / 2) ≤ Real.pi / 2 by linarith [Real.pi_pos])] at ht
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨ht.1, ht.2⟩)
    rw [he, integral_cos]
    norm_num
  have hperiod := hp.intervalIntegral_add_eq (-(Real.pi / 2)) 0
  have hsingle : (∫ t in (0 : ℝ)..Real.pi, |Real.cos t|) = 2 := by
    calc
      _ = ∫ t in -(Real.pi / 2)..(-(Real.pi / 2)) + Real.pi, |Real.cos t| := by
        simpa only [zero_add] using hperiod.symm
      _ = ∫ t in -(Real.pi / 2)..Real.pi / 2, |Real.cos t| := by
        congr 1 <;> ring
      _ = 2 := hbase
  have hdouble := hp.intervalIntegral_add_zsmul_eq (2 : ℤ) 0 hi
  norm_num [hsingle, zsmul_eq_mul] at hdouble
  exact hdouble

theorem integral_abs_cos_seven :
    (∫ t in (0 : ℝ)..2 * Real.pi, |Real.cos (7 * t)|) = 4 := by
  have hp : Function.Periodic (fun t : ℝ => |Real.cos t|) (2 * Real.pi) := by
    intro t
    simp [Real.cos_add_two_pi]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => |Real.cos t|) volume a b :=
    fun a b => Real.continuous_cos.abs.intervalIntegrable a b
  have hperiod := hp.intervalIntegral_add_zsmul_eq (7 : ℤ) 0 hi
  have hscale := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := 2 * Real.pi) (c := 7)
    (fun t : ℝ => |Real.cos t|) (by norm_num : (7 : ℝ) ≠ 0)
  have he : (∫ t in (0 : ℝ)..7 * (2 * Real.pi), |Real.cos t|) = 28 := by
    simpa [zsmul_eq_mul, integral_abs_cos, show (7 : ℝ) * 4 = 28 by norm_num]
      using hperiod
  norm_num [he, smul_eq_mul] at hscale
  exact hscale

theorem abs_seventh_mass : mass (fun x => |realCharacter 7 x|) = 2 / Real.pi := by
  have h := fourierCoeff_eq_intervalIntegral
    (fun x : Circle => ((|realCharacter 7 x| : ℝ) : ℂ)) 0 0
  change coefficient (fun x => |realCharacter 7 x|) 0 = _ at h
  rw [coefficient_zero] at h
  simp only [zero_add, neg_zero, fourier_zero, one_smul] at h
  have hint : (∫ t in (0 : ℝ)..2 * Real.pi,
      ((|realCharacter 7 (t : Circle)| : ℝ) : ℂ)) = (4 : ℂ) := by
    simp_rw [realCharacter_coe]
    norm_num only [Int.cast_ofNat]
    rw [intervalIntegral.integral_ofReal, integral_abs_cos_seven]
    norm_num
  rw [hint] at h
  have hr := congrArg Complex.re h
  norm_num [Complex.real_smul] at hr
  rw [hr]
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- Twice the complex mean coefficient, the real-harmonic normalization. -/
def curvatureHarmonic (K : ConvexBody) (n : ℤ) : ℂ :=
  2 * curvatureComplexCoefficient K 1 n

theorem curvatureWeight_coefficient (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℤ) :
    coefficient (curvatureWeight K) n =
      (curvatureComplexCoefficient K 1 (n - 7) +
        curvatureComplexCoefficient K 1 (n + 7)) / 2 +
        coefficient (fun x => |realCharacter 7 x|) n / 2 := by
  let r := OctagonalFourier.liftedCurvature K
  have hr : Integrable (fun x => (r x : ℂ)) haarAddCircle := by
    apply bounded_integrable (C := 1 / 2)
      (Complex.continuous_ofReal.measurable.comp
        (OctagonalFourier.liftedCurvature_measurable K))
    intro x
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
      OctagonalFourier.liftedCurvature_abs_le K hw x
  have hprod : Integrable (fun x => ((r x * realCharacter 7 x : ℝ) : ℂ))
      haarAddCircle := by
    apply bounded_integrable (C := 1 / 2)
      (Complex.continuous_ofReal.measurable.comp
        ((OctagonalFourier.liftedCurvature_measurable K).mul
          (realCharacter_measurable 7)))
    intro x
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact (mul_le_mul (OctagonalFourier.liftedCurvature_abs_le K hw x)
      (realCharacter_abs_le_one 7 x) (abs_nonneg _) (by norm_num)).trans_eq
      (mul_one _)
  have habs : Integrable (fun x => ((|realCharacter 7 x| / 2 : ℝ) : ℂ))
      haarAddCircle := by
    apply bounded_integrable (C := 1 / 2)
      (Complex.continuous_ofReal.measurable.comp
        ((realCharacter_measurable 7).abs.div_const 2))
    intro x
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
        div_le_div_of_nonneg_right (realCharacter_abs_le_one 7 x)
        (by norm_num : (0 : ℝ) ≤ 2)
  change coefficient
    (fun x => r x * realCharacter 7 x + |realCharacter 7 x| / 2) n = _
  rw [coefficient_add hprod habs, coefficient_realCharacter_mul hr]
  have hf : (fun x : Circle => |realCharacter 7 x| / 2) =
      fun x => (1 / 2 : ℝ) * |realCharacter 7 x| := by funext x; ring
  rw [hf, coefficient_const_mul]
  simp only [coefficient, r, OctagonalFourier.liftedCurvature_coefficient]
  push_cast
  ring

theorem curvatureWeight_low_moment (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℤ) (hn0 : 0 < n) (hn7 : n < 7) :
    moment (curvatureWeight K) n =
      (curvatureHarmonic K (n - 7) + curvatureHarmonic K (n + 7)) / 2 := by
  rw [moment, curvatureWeight_coefficient K hw n,
    abs_seventh_low_coefficient n hn0 hn7]
  dsimp [curvatureHarmonic]
  ring

theorem curvatureHarmonic_neg (K : ConvexBody) (n : ℤ) :
    curvatureHarmonic K (-n) = conj (curvatureHarmonic K n) := by
  have h := coefficient_neg (OctagonalFourier.liftedCurvature K) n
  simp only [coefficient, OctagonalFourier.liftedCurvature_coefficient] at h
  simp only [curvatureHarmonic, h, map_mul, map_ofNat]

/-- The mass is exactly the signed seventh-harmonic deficit. After rotating
the seventh coefficient to the negative real axis this becomes 2/pi−|r₇|. -/
theorem curvatureWeight_epsilon (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    epsilon (curvatureWeight K) = 2 / Real.pi + (curvatureHarmonic K 7).re := by
  have h := curvatureWeight_coefficient K hw 0
  rw [coefficient_zero, coefficient_zero, abs_seventh_mass] at h
  have hn := coefficient_neg (OctagonalFourier.liftedCurvature K) 7
  simp only [coefficient, OctagonalFourier.liftedCurvature_coefficient] at hn
  norm_num only [zero_sub, zero_add] at h
  rw [hn] at h
  have hr := congrArg Complex.re h
  simp [curvatureHarmonic, epsilon, Complex.add_re, Complex.div_re] at hr ⊢
  have hdiv : 2 * Real.pi / (Real.pi * Real.pi) / 2 = 1 / Real.pi := by
    field_simp [Real.pi_ne_zero]
  rw [hdiv] at hr
  rw [show (2 : ℝ) / Real.pi = 2 * (1 / Real.pi) by ring]
  linarith

/-- RM5, for the actual curvature of every width-one convex body. The
deficit is defined as the mass of the actual positive density. -/
theorem actual_curvature_ninth_constraint (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    (‖curvatureHarmonic K 9‖ - ‖curvatureHarmonic K 5‖) ^ 2 ≤
      2 * epsilon (curvatureWeight K) ^ 2 + epsilon (curvatureWeight K) *
        (‖curvatureHarmonic K 3‖ + ‖curvatureHarmonic K 11‖) := by
  let e := epsilon (curvatureWeight K)
  have he : 0 ≤ e := by
    dsimp [e, epsilon, mass]
    exact mul_nonneg (by norm_num) (integral_nonneg fun x =>
      (curvatureWeight_bounds K hw x).1)
  have hgram := actual_curvature_first_second_moment K hw
  have htwo := curvatureWeight_low_moment K hw 2 (by norm_num) (by norm_num)
  have hfour := curvatureWeight_low_moment K hw 4 (by norm_num) (by norm_num)
  norm_num only [show (2 - 7 : ℤ) = -5 by norm_num,
    show (2 + 7 : ℤ) = 9 by norm_num] at htwo
  norm_num only [show (4 - 7 : ℤ) = -3 by norm_num,
    show (4 + 7 : ℤ) = 11 by norm_num] at hfour
  have hcancel (r : ℝ) : 2 * (r / 2) = r := by ring
  have hreverse : |‖curvatureHarmonic K 9‖ - ‖curvatureHarmonic K 5‖| ≤
      2 * ‖moment (curvatureWeight K) 2‖ := by
    rw [htwo, curvatureHarmonic_neg]
    have h := abs_norm_sub_norm_le (curvatureHarmonic K 9)
      (-conj (curvatureHarmonic K 5))
    simpa [norm_div, norm_neg, Complex.norm_conj, sub_neg_eq_add, add_comm, hcancel] using h
  have htriangle : 2 * ‖moment (curvatureWeight K) 4‖ ≤
      ‖curvatureHarmonic K 3‖ + ‖curvatureHarmonic K 11‖ := by
    rw [hfour, curvatureHarmonic_neg, norm_div]
    norm_num
    simpa only [Complex.norm_conj, hcancel] using norm_add_le
      (conj (curvatureHarmonic K 3)) (curvatureHarmonic K 11)
  have hs := mul_le_mul hreverse hreverse (abs_nonneg _)
    (mul_nonneg (by norm_num) (norm_nonneg _))
  have hweighted := mul_le_mul_of_nonneg_left htriangle he
  dsimp [e] at he hweighted
  nlinarith [sq_abs (‖curvatureHarmonic K 9‖ - ‖curvatureHarmonic K 5‖)]

end Linderholm.PositiveMoments
