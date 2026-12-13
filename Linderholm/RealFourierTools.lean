/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CurvatureParseval

/-!
# Real/complex Fourier normalization and polarization

These lemmas expose the normalization used when converting Mathlib's complex
Parseval theorem to the manuscript's real sine/cosine coefficients. All
integrals are over the full interval [0,2*pi].
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace Linderholm.RealFourier

def complexCoefficient (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  fourierCoeffOn (show (0 : ℝ) < 2 * Real.pi by positivity) (fun t => (f t : ℂ)) n

def kernel (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((-(n : ℝ) * t : ℝ) : ℂ) * Complex.I)

theorem kernel_continuous (n : ℤ) : Continuous (kernel n) := by
  unfold kernel
  fun_prop

theorem kernel_explicit (n : ℤ) (t : ℝ) :
    kernel n t = (Real.cos ((n : ℝ) * t) : ℂ) -
      (Real.sin ((n : ℝ) * t) : ℂ) * Complex.I := by
  unfold kernel
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem kernel_norm (n : ℤ) (t : ℝ) : ‖kernel n t‖ = 1 := by
  simp [kernel, Complex.norm_exp, Complex.mul_re]

theorem kernel_neg (n : ℤ) (t : ℝ) : kernel (-n) t = conj (kernel n t) := by
  simp only [kernel_explicit, Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem kernel_add (n : ℤ) (t s : ℝ) : kernel n (t + s) = kernel n t * kernel n s := by
  unfold kernel
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem kernel_eq_fourier (n : ℤ) (t : ℝ) :
    kernel n t = fourier (-n) (t : AddCircle (2 * Real.pi)) := by
  rw [fourier_coe_apply]
  unfold kernel
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hp]
  <;> ring

theorem kernel_periodic (n : ℤ) : Function.Periodic (kernel n) (2 * Real.pi) := by
  intro t
  rw [kernel_eq_fourier, kernel_eq_fourier]
  congr 1
  simp

theorem complexCoefficient_integral (f : ℝ → ℝ) (n : ℤ) :
    complexCoefficient f n = (1 / (2 * Real.pi : ℝ) : ℝ) •
      ∫ t in (0 : ℝ)..2 * Real.pi, kernel n t * (f t : ℂ) := by
  rw [complexCoefficient, fourierCoeffOn_eq_integral]
  simp only [sub_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [smul_eq_mul, fourier_coe_apply]
  congr 1
  unfold kernel
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [sub_zero]
  push_cast
  field_simp [hp]

theorem complexCoefficient_norm_le {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) (n : ℤ) : ‖complexCoefficient f n‖ ≤ C := by
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi) (C := C)
    (f := fun t => kernel n t * (f t : ℂ)) (fun t _ => by
      simpa only [norm_mul, kernel_norm, one_mul, Complex.norm_real, Real.norm_eq_abs] using hC t)
  rw [complexCoefficient_integral, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  have h := mul_le_mul_of_nonneg_left hbound
    (show (0 : ℝ) ≤ 1 / (2 * Real.pi) by positivity)
  have he : (1 / (2 * Real.pi)) * (C * |2 * Real.pi - 0|) = C := by
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    field_simp [Real.pi_ne_zero]
  exact h.trans_eq he

theorem complexBounded_intervalIntegrable {f : ℝ → ℂ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ t, ‖f t‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  apply IntervalIntegrable.mono_fun' (g := fun _ => C) (by simp) hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall hC

theorem bounded_intervalIntegrable {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ t, |f t| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  apply IntervalIntegrable.mono_fun' (g := fun _ => C) (by simp) hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hC t

theorem kernel_product_intervalIntegrable {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ t, |f t| ≤ C) (n : ℤ) :
    IntervalIntegrable (fun t => kernel n t * (f t : ℂ)) volume 0 (2 * Real.pi) := by
  apply complexBounded_intervalIntegrable (f := fun t => kernel n t * (f t : ℂ)) (C := C)
    ((kernel_continuous n).measurable.mul (Complex.continuous_ofReal.measurable.comp hf))
  intro t
  simpa only [norm_mul, kernel_norm, one_mul, Complex.norm_real, Real.norm_eq_abs] using hC t

theorem complexCoefficient_add {f g : ℝ → ℝ} {C D : ℝ}
    (hf : Measurable f) (hC : ∀ t, |f t| ≤ C)
    (hg : Measurable g) (hD : ∀ t, |g t| ≤ D) (n : ℤ) :
    complexCoefficient (fun t => f t + g t) n =
      complexCoefficient f n + complexCoefficient g n := by
  simp only [complexCoefficient_integral, Complex.ofReal_add, mul_add]
  rw [intervalIntegral.integral_add (kernel_product_intervalIntegrable hf hC n)
    (kernel_product_intervalIntegrable hg hD n), smul_add]

theorem complexCoefficient_sub {f g : ℝ → ℝ} {C D : ℝ}
    (hf : Measurable f) (hC : ∀ t, |f t| ≤ C)
    (hg : Measurable g) (hD : ∀ t, |g t| ≤ D) (n : ℤ) :
    complexCoefficient (fun t => f t - g t) n =
      complexCoefficient f n - complexCoefficient g n := by
  simp only [complexCoefficient_integral, Complex.ofReal_sub, mul_sub]
  rw [intervalIntegral.integral_sub (kernel_product_intervalIntegrable hf hC n)
    (kernel_product_intervalIntegrable hg hD n), smul_sub]

theorem complexCoefficient_sub_of_continuous {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    complexCoefficient (fun t => f t - g t) n =
      complexCoefficient f n - complexCoefficient g n := by
  have hf' : Continuous (fun t => kernel n t * (f t : ℂ)) :=
    (kernel_continuous n).mul (Complex.continuous_ofReal.comp hf)
  have hg' : Continuous (fun t => kernel n t * (g t : ℂ)) :=
    (kernel_continuous n).mul (Complex.continuous_ofReal.comp hg)
  simp only [complexCoefficient_integral, Complex.ofReal_sub, mul_sub]
  rw [intervalIntegral.integral_sub (hf'.intervalIntegrable 0 _) (hg'.intervalIntegrable 0 _),
    smul_sub]

theorem periodic_integral_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hp : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, f (t + a)) =
      ∫ t in (0 : ℝ)..2 * Real.pi, f t := by
  rw [intervalIntegral.integral_comp_add_right, zero_add,
    add_comm (2 * Real.pi) a, hp.intervalIntegral_add_eq a 0, zero_add]

theorem complexCoefficient_const_mul (f : ℝ → ℝ) (c : ℝ) (n : ℤ) :
    complexCoefficient (fun t => c * f t) n = c • complexCoefficient f n := by
  simpa only [complexCoefficient, Complex.ofReal_mul, Complex.real_smul] using
    fourierCoeffOn.const_mul (fun t => (f t : ℂ)) (c : ℂ) n
      (show (0 : ℝ) < 2 * Real.pi by positivity)

theorem complexCoefficient_shift (f : ℝ → ℝ)
    (hp : Function.Periodic f (2 * Real.pi)) (a : ℝ) (n : ℤ) :
    complexCoefficient (fun t => f (t + a)) n =
      kernel n (-a) * complexCoefficient f n := by
  have hprod : Function.Periodic (fun t => kernel n t * (f t : ℂ)) (2 * Real.pi) := by
    intro t
    change kernel n (t + 2 * Real.pi) * (f (t + 2 * Real.pi) : ℂ) = kernel n t * (f t : ℂ)
    rw [kernel_periodic n t, hp t]
  have he (t : ℝ) : kernel n t * (f (t + a) : ℂ) =
      kernel n (-a) * (kernel n (t + a) * (f (t + a) : ℂ)) := by
    rw [← mul_assoc, ← kernel_add]
    congr 2
    ring
  simp only [complexCoefficient_integral, he]
  have hshift := periodic_integral_shift hprod a
  change (∫ t in (0 : ℝ)..2 * Real.pi, kernel n (t + a) * (f (t + a) : ℂ)) =
    ∫ t in (0 : ℝ)..2 * Real.pi, kernel n t * (f t : ℂ) at hshift
  rw [intervalIntegral.integral_const_mul, hshift]
  simp only [Complex.real_smul]
  ring

theorem complexCoefficient_neg_index (f : ℝ → ℝ) (n : ℤ) :
    complexCoefficient f (-n) = conj (complexCoefficient f n) := by
  simp only [complexCoefficient_integral, kernel_neg]
  have he (t : ℝ) : conj (kernel n t) * (f t : ℂ) = conj (kernel n t * (f t : ℂ)) := by
    simp
  simp_rw [he]
  rw [intervalIntegral.intervalIntegral_conj]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]

theorem complexCoefficient_const (c : ℝ) (n : ℤ) :
    complexCoefficient (fun _ => c) n = if n = 0 then (c : ℂ) else 0 := by
  letI : Fact (0 < 2 * Real.pi - 0) := ⟨by simpa using (show 0 < 2 * Real.pi by positivity)⟩
  change fourierCoeff
    (AddCircle.liftIoc (2 * Real.pi - 0) 0 (fun _ : ℝ => (c : ℂ))) n = _
  have he : AddCircle.liftIoc (2 * Real.pi - 0) 0 (fun _ : ℝ => (c : ℂ)) =
      fun t : AddCircle (2 * Real.pi - 0) => (c : ℂ) * fourier 0 t := by
    funext t
    simp [AddCircle.liftIoc, fourier_zero]
  rw [he, fourierCoeff.const_mul, fourierCoeff_fourier]
  by_cases hn : n = 0 <;> simp [hn, Pi.single_apply]

theorem complexCoefficient_zero (f : ℝ → ℝ) :
    complexCoefficient f 0 =
      (((∫ t in (0 : ℝ)..2 * Real.pi, f t) / (2 * Real.pi) : ℝ) : ℂ) := by
  rw [complexCoefficient_integral]
  simp only [kernel, Int.cast_zero, neg_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, one_mul, intervalIntegral.integral_ofReal, Complex.real_smul]
  push_cast
  ring

theorem kernel_even_add_pi (k : ℕ) (t : ℝ) :
    kernel ((2 * k : ℕ) : ℤ) (t + Real.pi) = kernel ((2 * k : ℕ) : ℤ) t := by
  have ha : ((2 * k : ℕ) : ℝ) * (t + Real.pi) =
      ((2 * k : ℕ) : ℝ) * t + (k : ℝ) * (2 * Real.pi) := by push_cast; ring
  have hc := cosWave_period_end k
  have hs := sinWave_period_end k
  dsimp [cosWave, sinWave] at hc hs
  rw [kernel_explicit, kernel_explicit]
  simp only [Int.cast_natCast, ha, Real.cos_add, Real.sin_add, hc, hs,
    mul_one, mul_zero, sub_zero, zero_add, add_zero]

/-- Cancellation over two half-periods only needs an almost everywhere
antipodal identity. This includes nonsmooth curvature densities. -/
theorem integral_zero_of_ae_antipodal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf₁ : IntervalIntegrable f volume 0 Real.pi)
    (hf₂ : IntervalIntegrable f volume Real.pi (2 * Real.pi))
    (hanti : ∀ᵐ t : ℝ, f (t + Real.pi) = -f t) :
    (∫ t in (0 : ℝ)..2 * Real.pi, f t) = 0 := by
  have hshift : (∫ t in Real.pi..2 * Real.pi, f t) =
      -(∫ t in (0 : ℝ)..Real.pi, f t) := by
    calc
      (∫ t in Real.pi..2 * Real.pi, f t) =
          ∫ t in (0 : ℝ)..Real.pi, f (t + Real.pi) := by
        rw [intervalIntegral.integral_comp_add_right]
        congr 1 <;> ring
      _ = ∫ t in (0 : ℝ)..Real.pi, -f t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hanti] with t ht _
        exact ht
      _ = _ := intervalIntegral.integral_neg
  rw [← intervalIntegral.integral_add_adjacent_intervals hf₁ hf₂, hshift, add_neg_cancel]

theorem complexCoefficient_even_zero {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ t, |f t| ≤ C)
    (hanti : ∀ᵐ t : ℝ, f (t + Real.pi) = -f t) (k : ℕ) :
    complexCoefficient f ((2 * k : ℕ) : ℤ) = 0 := by
  have hprod : Measurable (fun t => kernel ((2 * k : ℕ) : ℤ) t * (f t : ℂ)) :=
    (kernel_continuous _).measurable.mul (Complex.continuous_ofReal.measurable.comp hf)
  have hb : ∀ t, ‖kernel ((2 * k : ℕ) : ℤ) t * (f t : ℂ)‖ ≤ C := by
    intro t
    simpa only [norm_mul, kernel_norm, one_mul, Complex.norm_real, Real.norm_eq_abs] using hC t
  rw [complexCoefficient_integral]
  have hz := integral_zero_of_ae_antipodal
    (complexBounded_intervalIntegrable hprod hb 0 Real.pi)
    (complexBounded_intervalIntegrable hprod hb Real.pi (2 * Real.pi))
    (show ∀ᵐ t : ℝ,
        kernel ((2 * k : ℕ) : ℤ) (t + Real.pi) * (f (t + Real.pi) : ℂ) =
          -(kernel ((2 * k : ℕ) : ℤ) t * (f t : ℂ)) by
      filter_upwards [hanti] with t ht
      rw [kernel_even_add_pi, ht, Complex.ofReal_neg, mul_neg])
  rw [hz, smul_zero]

theorem real_cos_product_bounded {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) (n : ℕ) (t : ℝ) : |f t * cosWave n t| ≤ C := by
  rw [abs_mul]
  exact ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg (f t))).trans_eq
    (mul_one _)).trans (hC t)

theorem real_sin_product_bounded {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) (n : ℕ) (t : ℝ) : |f t * sinWave n t| ≤ C := by
  rw [abs_mul]
  exact ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg (f t))).trans_eq
    (mul_one _)).trans (hC t)

/-- The exact factor two between the real and complex conventions. -/
theorem complexCoefficient_nat {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ t, |f t| ≤ C) (n : ℕ) :
    complexCoefficient f (n : ℤ) =
      ((cosCoefficient f n : ℂ) - (sinCoefficient f n : ℂ) * Complex.I) / 2 := by
  have hc := (cosWave_contDiff n).continuous.measurable
  have hs := (sinWave_contDiff n).continuous.measurable
  have hic : IntervalIntegrable (fun t => ((f t * cosWave n t : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := by
    apply complexBounded_intervalIntegrable (f := fun t => ((f t * cosWave n t : ℝ) : ℂ))
      (C := C) (Complex.continuous_ofReal.measurable.comp (hf.mul hc))
    intro t
    simpa only [Complex.norm_real, Real.norm_eq_abs] using real_cos_product_bounded hC n t
  have his : IntervalIntegrable (fun t => ((f t * sinWave n t : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := by
    apply complexBounded_intervalIntegrable (f := fun t => ((f t * sinWave n t : ℝ) : ℂ))
      (C := C) (Complex.continuous_ofReal.measurable.comp (hf.mul hs))
    intro t
    simpa only [Complex.norm_real, Real.norm_eq_abs] using real_sin_product_bounded hC n t
  have hk : (fun t : ℝ => kernel (n : ℤ) t * (f t : ℂ)) =
      fun t => ((f t * cosWave n t : ℝ) : ℂ) -
        ((f t * sinWave n t : ℝ) : ℂ) * Complex.I := by
    funext t
    rw [kernel_explicit]
    simp only [cosWave, sinWave, Int.cast_natCast, Complex.ofReal_mul]
    ring
  rw [complexCoefficient_integral, hk, intervalIntegral.integral_sub hic (his.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  simp only [Complex.real_smul, cosCoefficient, sinCoefficient]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt Real.pi_pos)
  field_simp [hp]
  <;> ring

theorem complexCoefficient_nat_norm_sq {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ t, |f t| ≤ C) (n : ℕ) :
    ‖complexCoefficient f (n : ℤ)‖ ^ 2 =
      (cosCoefficient f n ^ 2 + sinCoefficient f n ^ 2) / 4 := by
  rw [← Complex.normSq_eq_norm_sq, complexCoefficient_nat hf hC]
  simp [Complex.normSq_apply, pow_two]
  <;> ring

theorem bounded_parseval {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ t, |f t| ≤ C) :
    HasSum (fun n : ℤ => ‖complexCoefficient f n‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, f t ^ 2) := by
  have hmem : MemLp (fun t => (f t : ℂ)) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun t => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hC t
  have h := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 2 * Real.pi by positivity) hmem
  simpa only [complexCoefficient, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sub_zero, smul_eq_mul] using h

/-- The cross term in Parseval, written as a real inner product of the
complex coefficients. -/
theorem bounded_parseval_product {f g : ℝ → ℝ} {C D : ℝ}
    (hf : Measurable f) (hC : ∀ t, |f t| ≤ C)
    (hg : Measurable g) (hD : ∀ t, |g t| ≤ D) :
    HasSum (fun n : ℤ => inner ℝ (complexCoefficient f n) (complexCoefficient g n))
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, f t * g t) := by
  have hplus : ∀ t, |f t + g t| ≤ C + D := fun t =>
    (abs_add_le _ _).trans (add_le_add (hC t) (hD t))
  have hminus : ∀ t, |f t - g t| ≤ C + D := by
    intro t
    have h : |f t - g t| ≤ |f t| + |g t| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (f t) (g t)
    exact h.trans (add_le_add (hC t) (hD t))
  have hs := ((bounded_parseval (hf.add hg) hplus).sub
    (bounded_parseval (hf.sub hg) hminus)).mul_left (1 / 4 : ℝ)
  have hCf : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
  have hDg : 0 ≤ D := (abs_nonneg (g 0)).trans (hD 0)
  have hibound : ∀ t, |(f t + g t) ^ 2| ≤ (C + D) ^ 2 := by
    intro t
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := hplus t
    nlinarith [sq_abs (f t + g t), abs_nonneg (f t + g t)]
  have hjbound : ∀ t, |(f t - g t) ^ 2| ≤ (C + D) ^ 2 := by
    intro t
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := hminus t
    nlinarith [sq_abs (f t - g t), abs_nonneg (f t - g t)]
  have hi := bounded_intervalIntegrable ((hf.add hg).pow_const 2) hibound 0 (2 * Real.pi)
  have hj := bounded_intervalIntegrable ((hf.sub hg).pow_const 2) hjbound 0 (2 * Real.pi)
  have hint : (∫ t in (0 : ℝ)..2 * Real.pi, (f + g) t ^ 2) -
        (∫ t in (0 : ℝ)..2 * Real.pi, (f - g) t ^ 2) =
      4 * ∫ t in (0 : ℝ)..2 * Real.pi, f t * g t := by
    rw [← intervalIntegral.integral_sub hi hj]
    have he : (fun t => (f + g) t ^ 2 - (f - g) t ^ 2) =
        fun t => 4 * (f t * g t) := by
      funext t
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [he, intervalIntegral.integral_const_mul]
  convert hs using 1
  · funext n
    change _ = 1 / 4 * (‖complexCoefficient (fun t => f t + g t) n‖ ^ 2 -
      ‖complexCoefficient (fun t => f t - g t) n‖ ^ 2)
    rw [complexCoefficient_add hf hC hg hD, complexCoefficient_sub hf hC hg hD,
      norm_add_sq_real, norm_sub_sq_real]
    ring
  · rw [← mul_sub, hint]
    ring

end Linderholm.RealFourier
