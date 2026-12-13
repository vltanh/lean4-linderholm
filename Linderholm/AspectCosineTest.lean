/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CircleRealTools

/-!
# Exact two-frequency dual test for aspect descent

The absolute integral of cos t + (5/14) cos(3t) is computed at its single
zero in the first quadrant. Translation aligns the seventh coefficient
and determines the phase of the third harmonic.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set AddCircle
open scoped ComplexConjugate

namespace Linderholm.AspectCosineTest

open CircleRealTools JointHarmonicIntegration

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def lambda : ℝ := 5 / 14
def massConstant : ℝ := (38 * Real.sqrt 95 - 185) / 105
def wave (t : ℝ) : ℝ := Real.cos t + lambda * Real.cos (3 * t)
def primitive (t : ℝ) : ℝ := Real.sin t + (5 / 42) * Real.sin (3 * t)
def cut : ℝ := Real.arcsin (Real.sqrt 95 / 10)

theorem wave_continuous : Continuous wave := by unfold wave; fun_prop

theorem wave_formula (t : ℝ) : wave t = Real.cos t * (20 * Real.cos t ^ 2 - 1) / 14 := by
  rw [wave, Real.cos_three_mul]
  unfold lambda
  ring

theorem wave_even (t : ℝ) : wave (-t) = wave t := by
  simp [wave, mul_neg, Real.cos_neg]

theorem wave_antipodal (t : ℝ) : wave (t + Real.pi) = -wave t := by
  rw [wave_formula, wave_formula, Real.cos_add_pi]
  ring

theorem cut_properties : 0 ≤ cut ∧ cut ≤ Real.pi / 2 ∧
    Real.sin cut = Real.sqrt 95 / 10 ∧ Real.cos cut ^ 2 = 1 / 20 := by
  have hs0 := Real.sqrt_nonneg (95 : ℝ)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 95 by norm_num)
  have hlo : (-1 : ℝ) ≤ Real.sqrt 95 / 10 := by linarith
  have hhi : Real.sqrt 95 / 10 ≤ (1 : ℝ) := by nlinarith
  have he : Real.sin cut = Real.sqrt 95 / 10 := Real.sin_arcsin hlo hhi
  refine ⟨Real.arcsin_nonneg.mpr (by positivity), Real.arcsin_le_pi_div_two _, he, ?_⟩
  have h := Real.sin_sq_add_cos_sq cut
  rw [he] at h
  nlinarith

theorem wave_nonneg_before {t : ℝ} (ht : t ∈ Icc 0 cut) : 0 ≤ wave t := by
  have hc0 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans cut_properties.2.1⟩
  have hcc : 0 ≤ Real.cos cut := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, cut_properties.1], cut_properties.2.1⟩
  have hle : Real.cos cut ≤ Real.cos t := Real.cos_le_cos_of_nonneg_of_le_pi
    ht.1 (by linarith [cut_properties.2.1, Real.pi_pos]) ht.2
  have hsq := Analytic.square_monotone hcc hle
  have hrad : 0 ≤ 20 * Real.cos t ^ 2 - 1 := by linarith [cut_properties.2.2.2]
  rw [wave_formula]
  positivity

theorem wave_nonpos_after {t : ℝ} (ht : t ∈ Icc cut (Real.pi / 2)) : wave t ≤ 0 := by
  have hc0 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, ht.1, cut_properties.1], ht.2⟩
  have hle : Real.cos t ≤ Real.cos cut := Real.cos_le_cos_of_nonneg_of_le_pi
    cut_properties.1 (by linarith [ht.2, Real.pi_pos]) ht.1
  have hsq := Analytic.square_monotone hc0 hle
  have hrad : 20 * Real.cos t ^ 2 - 1 ≤ 0 := by linarith [cut_properties.2.2.2]
  rw [wave_formula]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc0 hrad) (by norm_num)

theorem primitive_hasDerivAt (t : ℝ) : HasDerivAt primitive (wave t) t := by
  have h := (Real.hasDerivAt_sin t).add
    ((((hasDerivAt_id t).const_mul 3).sin).const_mul (5 / 42 : ℝ))
  convert h using 1
  · rfl
  · simp only [wave, lambda, id] <;> ring

theorem integral_wave (a b : ℝ) : (∫ t in a..b, wave t) = primitive b - primitive a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_hasDerivAt t)
    (wave_continuous.intervalIntegrable a b)

theorem sin_triple (t : ℝ) : Real.sin (3 * t) = 3 * Real.sin t - 4 * Real.sin t ^ 3 := by
  rw [show 3 * t = 2 * t + t by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  have h := congrArg (fun q : ℝ => Real.sin t * q) (Real.sin_sq_add_cos_sq t)
  nlinarith only [h]

theorem primitive_cut : primitive cut = 19 * Real.sqrt 95 / 210 := by
  have hs := cut_properties.2.2.1
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 95 by norm_num)
  have hcube : Real.sqrt (95 : ℝ) ^ 3 = 95 * Real.sqrt 95 := by
    calc
      _ = Real.sqrt 95 * Real.sqrt 95 ^ 2 := by ring
      _ = _ := by rw [hsq]; ring
  unfold primitive
  rw [sin_triple, hs]
  nlinarith

theorem primitive_end : primitive (Real.pi / 2) = (37 / 42 : ℝ) := by
  rw [primitive, Real.sin_pi_div_two,
    show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.sin_add]
  norm_num

theorem integral_abs_quadrant :
    (∫ t in (0 : ℝ)..Real.pi / 2, |wave t|) = massConstant / 2 := by
  have hi (a b : ℝ) : IntervalIntegrable (fun t => |wave t|) volume a b :=
    wave_continuous.abs.intervalIntegrable a b
  have hleft : (∫ t in (0 : ℝ)..cut, |wave t|) = primitive cut := by
    calc
      _ = ∫ t in (0 : ℝ)..cut, wave t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le cut_properties.1] at ht
        exact abs_of_nonneg (wave_nonneg_before ht)
      _ = _ := by rw [integral_wave]; simp [primitive]
  have hright : (∫ t in cut..Real.pi / 2, |wave t|) =
      primitive cut - primitive (Real.pi / 2) := by
    calc
      _ = ∫ t in cut..Real.pi / 2, -wave t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le cut_properties.2.1] at ht
        exact abs_of_nonpos (wave_nonpos_after ht)
      _ = _ := by rw [intervalIntegral.integral_neg, integral_wave]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 cut) (hi cut (Real.pi / 2)),
    hleft, hright, primitive_cut, primitive_end, massConstant]
  ring

theorem integral_abs_wave :
    (∫ t in (0 : ℝ)..2 * Real.pi, |wave t|) = 2 * massConstant := by
  have hp : Function.Periodic (fun t => |wave t|) Real.pi := by
    intro t
    change |wave (t + Real.pi)| = |wave t|
    rw [wave_antipodal, abs_neg]
  have hi (a b : ℝ) : IntervalIntegrable (fun t => |wave t|) volume a b :=
    wave_continuous.abs.intervalIntegrable a b
  have hnegative : (∫ t in -(Real.pi / 2)..(0 : ℝ), |wave t|) = massConstant / 2 := by
    have h := intervalIntegral.integral_comp_neg
      (a := (0 : ℝ)) (b := Real.pi / 2) (fun t => |wave t|)
    simp only [wave_even, neg_zero] at h
    exact h.symm.trans integral_abs_quadrant
  have hcentral : (∫ t in -(Real.pi / 2)..Real.pi / 2, |wave t|) = massConstant := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-(Real.pi / 2)) 0)
      (hi 0 (Real.pi / 2)), hnegative, integral_abs_quadrant]
    ring
  have hperiod := hp.intervalIntegral_add_eq (-(Real.pi / 2)) 0
  have hsingle : (∫ t in (0 : ℝ)..Real.pi, |wave t|) = massConstant := by
    have he : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    simpa only [zero_add, he, hcentral] using hperiod.symm
  have hdouble := hp.intervalIntegral_add_zsmul_eq (2 : ℤ) 0 hi
  simpa only [zero_add, zsmul_eq_mul, smul_eq_mul, Int.cast_ofNat, hsingle] using hdouble

theorem integral_abs_wave_seven :
    (∫ t in (0 : ℝ)..2 * Real.pi, |wave (7 * t)|) = 2 * massConstant := by
  have hp : Function.Periodic (fun t => |wave t|) (2 * Real.pi) := by
    intro t
    change |wave (t + 2 * Real.pi)| = |wave t|
    rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring,
      wave_antipodal, wave_antipodal, neg_neg]
  have hi (a b : ℝ) : IntervalIntegrable (fun t => |wave t|) volume a b :=
    wave_continuous.abs.intervalIntegrable a b
  have hperiod := hp.intervalIntegral_add_zsmul_eq (7 : ℤ) 0 hi
  have hscale := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := 2 * Real.pi) (c := 7)
    (fun t => |wave t|) (by norm_num : (7 : ℝ) ≠ 0)
  have he : (∫ t in (0 : ℝ)..7 * (2 * Real.pi), |wave t|) = 14 * massConstant := by
    convert hperiod using 1 <;>
      simp only [zero_add, zsmul_eq_mul, smul_eq_mul, Int.cast_ofNat, integral_abs_wave] <;> ring
  rw [mul_zero, he] at hscale
  norm_num [smul_eq_mul] at hscale
  linarith

def circleWave (z : ℂ) (x : OctagonalFourier.Circle) : ℝ :=
  (z * fourier 7 x).re + lambda * (z ^ 3 * fourier 21 x).re

theorem circleWave_bound (z : ℂ) (hz : ‖z‖ = 1) (x : OctagonalFourier.Circle) : |circleWave z x| ≤ 1 + lambda := by
  have h₁ : |(z * fourier 7 x).re| ≤ 1 := by
    simpa only [norm_mul, hz, character_norm, one_mul] using Complex.abs_re_le_norm (z * fourier 7 x)
  have h₂ : |(z ^ 3 * fourier 21 x).re| ≤ 1 := by
    have hnorm : ‖z ^ 3 * fourier 21 x‖ = 1 := by
      rw [norm_mul, norm_pow, hz, one_pow, character_norm, one_mul]
    exact (Complex.abs_re_le_norm _).trans_eq hnorm
  unfold circleWave
  have h := abs_add_le (z * fourier 7 x).re (lambda * (z ^ 3 * fourier 21 x).re)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ lambda by norm_num [lambda])] at h
  have hm := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ lambda by norm_num [lambda])
  linarith

theorem circleWave_abs_integrable (z : ℂ) (hz : ‖z‖ = 1) :
    Integrable (fun x => |circleWave z x|) haarAddCircle := by
  apply Integrable.of_bound (by unfold circleWave; fun_prop) (1 + lambda)
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_abs] using circleWave_bound z hz x

theorem unphased_abs_mean :
    (∫ x : OctagonalFourier.Circle, |circleWave 1 x| ∂haarAddCircle) = massConstant / Real.pi := by
  have hf := complex_integrable_of_bound
    (show Measurable (fun x : OctagonalFourier.Circle => |circleWave 1 x|) by unfold circleWave; fun_prop)
    (fun x => by simpa only [abs_abs] using circleWave_bound 1 (by norm_num) x)
  rw [real_integral_eq_interval _ hf]
  have he (t : ℝ) : circleWave 1 (t : OctagonalFourier.Circle) = wave (7 * t) := by
    simp only [circleWave, one_pow, one_mul, PositiveMoments.fourier_real,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero, Int.cast_ofNat, wave]
    rw [show (21 : ℝ) * t = 3 * (7 * t) by ring]
  simp_rw [he]
  rw [integral_abs_wave_seven]
  field_simp [Real.pi_ne_zero]

theorem phased_abs_mean (z : ℂ) (hz : ‖z‖ = 1) :
    (∫ x : OctagonalFourier.Circle, |circleWave z x| ∂haarAddCircle) = massConstant / Real.pi := by
  let a := CircleRealTools.phaseShift 7 z
  have h₇ : fourier 7 a = z := CircleRealTools.phaseShift_character 7 (by norm_num) z hz
  have h₂₁ : fourier 21 a = z ^ 3 := by
    have h := character_index_nat_mul 7 3 a
    norm_num only [Nat.cast_ofNat, Int.reduceMul] at h
    rw [h, h₇]
  have he : (fun x : OctagonalFourier.Circle => |circleWave z x|) = fun x => |circleWave 1 (x + a)| := by
    funext x
    simp only [circleWave, OctagonalFourier.character_add, h₇, h₂₁, one_pow, one_mul]
    congr 1
    rw [mul_comm (fourier 7 x) z, mul_comm (fourier 21 x) (z ^ 3)]
  rw [he, integral_add_right_eq_self (fun x : OctagonalFourier.Circle => |circleWave 1 x|) a,
    unphased_abs_mean]

theorem massConstant_pos : 0 < massConstant := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 95 by norm_num)
  have hsr := Real.sqrt_nonneg (95 : ℝ)
  unfold massConstant
  nlinarith

/-- The aligned dual test includes the triple phase; no independent phase
assumption is imposed on the twenty-first coefficient. -/
theorem seventh_le_test (f : OctagonalFourier.Circle → ℝ) (hf : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) :
    2 * ‖fourierCoeff (fun x => (f x : ℂ)) 7‖ ≤
      (2 * massConstant / Real.pi) * M +
        lambda * (2 * ‖fourierCoeff (fun x => (f x : ℂ)) 21‖) := by
  have hI := complex_integrable_of_bound hf hb
  let A := fourierCoeff (fun x => (f x : ℂ)) 7
  let B := fourierCoeff (fun x => (f x : ℂ)) 21
  let z := unitDirection A
  have hz : ‖z‖ = 1 := unitDirection_norm A
  have hpair₇ := integral_pairing f hI 7 z
  have hpair₂₁ := integral_pairing f hI 21 (z ^ 3)
  have hpair : (∫ x : OctagonalFourier.Circle, f x * circleWave z x ∂haarAddCircle) =
      ‖A‖ + lambda * (star (z ^ 3) * B).re := by
    have he : (fun x => f x * circleWave z x) = fun x =>
        f x * (z * fourier 7 x).re + lambda * (f x * (z ^ 3 * fourier 21 x).re) := by
      funext x
      unfold circleWave
      ring
    rw [he, integral_add (pairing_integrable f hI 7 z)
      ((pairing_integrable f hI 21 (z ^ 3)).const_mul lambda), integral_const_mul,
      hpair₇, hpair₂₁]
    simp only [A, B, z, unitDirection_alignment, Complex.ofReal_re]
  have hprodI : Integrable (fun x => f x * circleWave z x) haarAddCircle := by
    have he : (fun x => f x * circleWave z x) = fun x =>
        f x * (z * fourier 7 x).re + lambda * (f x * (z ^ 3 * fourier 21 x).re) := by
      funext x
      unfold circleWave
      ring
    rw [he]
    exact (pairing_integrable f hI 7 z).add ((pairing_integrable f hI 21 (z ^ 3)).const_mul lambda)
  have hpoint (x : OctagonalFourier.Circle) : f x * circleWave z x ≤ M * |circleWave z x| := by
    have h := le_abs_self (f x * circleWave z x)
    rw [abs_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _))
  have h := integral_mono hprodI ((circleWave_abs_integrable z hz).const_mul M) hpoint
  rw [hpair, integral_const_mul, phased_abs_mean z hz] at h
  have hB : -(‖B‖) ≤ (star (z ^ 3) * B).re := by
    have hb' := Complex.abs_re_le_norm (star (z ^ 3) * B)
    simp only [norm_mul, norm_star, norm_pow, hz, one_pow, one_mul] at hb'
    exact (abs_le.mp hb').1
  have hscaled := mul_le_mul_of_nonneg_left hB (show 0 ≤ lambda by norm_num [lambda])
  dsimp [A, B] at h hscaled
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith

end Linderholm.AspectCosineTest
