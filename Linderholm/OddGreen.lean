/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.BlochGreen

/-!
# The full odd Green kernel, including the resonant first class

The two first harmonics are omitted explicitly. The remaining coefficients
are evaluated from an elementary cell and summed by the ordinary Fourier
inversion theorem. Both endpoints and both resonant integrals are included.
No summation identity is assumed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory AddCircle
open scoped BigOperators ComplexConjugate

namespace Linderholm.OddGreen

open ResidualTrig (phase)
open BlochGreen (phase_zero phase_neg phase_eq_exp phase_continuous
  phase_hasDerivAt phase_scaled_hasDerivAt phase_int_period phase_neg_mul phase_mul_neg)

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

def cell (x : ℝ) : ℝ :=
  (Real.cos x + (2 * x - Real.pi) * Real.sin x) / 4

def cellD (x : ℝ) : ℝ :=
  (Real.sin x + (2 * x - Real.pi) * Real.cos x) / 4

def cellDD (x : ℝ) : ℝ :=
  (3 * Real.cos x - (2 * x - Real.pi) * Real.sin x) / 4

theorem cell_continuous : Continuous cell := by unfold cell; fun_prop
theorem cellD_continuous : Continuous cellD := by unfold cellD; fun_prop

theorem cell_hasDerivAt (x : ℝ) : HasDerivAt cell (cellD x) x := by
  convert ((Real.hasDerivAt_cos x).add
    ((((hasDerivAt_id x).const_mul 2).sub_const Real.pi).mul
      (Real.hasDerivAt_sin x))).div_const 4 using 1
  · funext y
    simp only [cell, Pi.add_apply, Pi.mul_apply, id] <;> ring
  · simp only [cellD, id]
    ring

theorem cellD_hasDerivAt (x : ℝ) : HasDerivAt cellD (cellDD x) x := by
  convert ((Real.hasDerivAt_sin x).add
    ((((hasDerivAt_id x).const_mul 2).sub_const Real.pi).mul
      (Real.hasDerivAt_cos x))).div_const 4 using 1
  · funext y
    simp only [cellD, Pi.add_apply, Pi.mul_apply, id] <;> ring
  · simp only [cellDD, id]
    ring

theorem cell_ode (x : ℝ) : cellDD x + cell x = Real.cos x := by
  unfold cellDD cell
  ring

@[simp] theorem cell_zero : cell 0 = 1 / 4 := by simp [cell]
@[simp] theorem cell_pi : cell Real.pi = -1 / 4 := by simp [cell]
@[simp] theorem cellD_zero : cellD 0 = -Real.pi / 4 := by simp [cellD]
@[simp] theorem cellD_pi : cellD Real.pi = -Real.pi / 4 := by simp [cellD]; ring

def frequency (k : ℤ) : ℝ := 1 + 2 * (k : ℝ)
def denominator (k : ℤ) : ℝ := frequency k ^ 2 - 1

theorem phase_pi : phase Real.pi = -1 := by apply Complex.ext <;> simp [phase]

theorem character_endpoint (k : ℤ) : phase (-frequency k * Real.pi) = -1 := by
  rw [show -frequency k * Real.pi = -Real.pi + (-k : ℤ) * (2 * Real.pi) by
    unfold frequency; push_cast; ring, ResidualTrig.phase_add, phase_int_period]
  rw [phase_neg, phase_pi]
  simp

theorem denominator_ne_zero {k : ℤ} (h₀ : k ≠ 0) (hNegOne : k ≠ -1) :
    denominator k ≠ 0 := by
  have h₀' : (k : ℝ) ≠ 0 := by exact_mod_cast h₀
  have h₁' : (k : ℝ) + 1 ≠ 0 := by
    intro h
    have : (k : ℝ) = -1 := by linarith
    exact hNegOne (by exact_mod_cast this)
  have he : denominator k = 4 * (k : ℝ) * ((k : ℝ) + 1) := by
    unfold denominator frequency
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (by norm_num) h₀') h₁'

def cosinePrimitive (m x : ℝ) : ℂ :=
  phase (-m * x) * (-(Real.sin x : ℂ) + Complex.I * (m : ℂ) * (Real.cos x : ℂ)) /
    ((m ^ 2 - 1 : ℝ) : ℂ)

theorem cosinePrimitive_hasDerivAt (m x : ℝ) (hm : m ^ 2 - 1 ≠ 0) :
    HasDerivAt (cosinePrimitive m) (phase (-m * x) * (Real.cos x : ℂ)) x := by
  have hd := ((phase_scaled_hasDerivAt m x).mul
    ((Real.hasDerivAt_sin x).ofReal_comp.neg.add
      ((Real.hasDerivAt_cos x).ofReal_comp.const_mul (Complex.I * (m : ℂ))))).div_const
        (((m ^ 2 - 1 : ℝ) : ℂ))
  convert hd using 1
  · rfl
  · simp only [Pi.add_apply, Pi.neg_apply, Complex.ofReal_neg]
    rw [BlochGreen.derivative_numerator_algebra]
    push_cast
    have hd : (m : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hm
    rw [mul_div_cancel_right₀ _ hd]

def cellPrimitive (m x : ℝ) : ℂ :=
  (phase (-m * x) * ((cellD x : ℂ) + Complex.I * (m : ℂ) * (cell x : ℂ)) -
    cosinePrimitive m x) / ((m ^ 2 - 1 : ℝ) : ℂ)

theorem cellPrimitive_hasDerivAt (m x : ℝ) (hm : m ^ 2 - 1 ≠ 0) :
    HasDerivAt (cellPrimitive m) (phase (-m * x) * (cell x : ℂ)) x := by
  have hd := (((phase_scaled_hasDerivAt m x).mul
    ((cellD_hasDerivAt x).ofReal_comp.add
      ((cell_hasDerivAt x).ofReal_comp.const_mul (Complex.I * (m : ℂ))))).sub
        (cosinePrimitive_hasDerivAt m x hm)).div_const (((m ^ 2 - 1 : ℝ) : ℂ))
  convert hd using 1
  · rfl
  · have hode : (cellDD x : ℂ) = -(cell x : ℂ) + (Real.cos x : ℂ) := by
      exact_mod_cast (show cellDD x = -cell x + Real.cos x by linarith [cell_ode x])
    rw [hode]
    have ha (e F D C : ℂ) :
        (-Complex.I * (m : ℂ) * e) * (D + Complex.I * (m : ℂ) * F) +
        e * (-F + C + Complex.I * (m : ℂ) * D) - e * C =
          e * F * (((m : ℂ) ^ 2) - 1) := by
      calc
        _ = (-Complex.I * (m : ℂ) * e) * (D + Complex.I * (m : ℂ) * F) +
            e * (-F + Complex.I * (m : ℂ) * D) := by ring
        _ = _ := BlochGreen.derivative_numerator_algebra e F D m
    simp only [Pi.add_apply]
    rw [ha]
    push_cast
    have hd : (m : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hm
    rw [mul_div_cancel_right₀ _ hd]

theorem integral_nonresonant (k : ℤ) (h₀ : k ≠ 0) (hNegOne : k ≠ -1) :
    (∫ x in (0 : ℝ)..Real.pi, phase (-frequency k * x) * (cell x : ℂ)) =
      (Real.pi : ℂ) / (2 * (denominator k : ℂ)) := by
  have hd := denominator_ne_zero h₀ hNegOne
  change frequency k ^ 2 - 1 ≠ 0 at hd
  have hI : IntervalIntegrable
      (fun x : ℝ => phase (-frequency k * x) * (cell x : ℂ)) volume 0 Real.pi := by
    exact ((phase_continuous.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp cell_continuous)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => cellPrimitive_hasDerivAt (frequency k) x hd) hI]
  simp only [cellPrimitive, cosinePrimitive, character_endpoint, mul_zero,
    phase_zero, cell_zero, cell_pi, cellD_zero, cellD_pi, Real.sin_zero,
    Real.sin_pi, Real.cos_zero, Real.cos_pi]
  unfold denominator
  push_cast
  have hd' : (frequency k : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hd
  field_simp [hd']
  <;> ring

/-- The first Fourier coefficient vanishes by an actual primitive, including
the polynomial term responsible for removing the resonance. -/
def resonantPrimitive (x : ℝ) : ℂ :=
  ((x : ℂ) - Complex.I * ((x : ℂ) ^ 2 - (Real.pi : ℂ) * (x : ℂ)) +
    phase (-2 * x) * (-(x : ℂ) + (Real.pi : ℂ) / 2 + Complex.I)) / 8

theorem resonantPrimitive_hasDerivAt (x : ℝ) :
    HasDerivAt resonantPrimitive (phase (-x) * (cell x : ℂ)) x := by
  have hid := (hasDerivAt_id x).ofReal_comp
  have hd := ((hid.sub (((hid.pow 2).sub (hid.const_mul (Real.pi : ℂ))).const_mul Complex.I)).add
    ((phase_scaled_hasDerivAt 2 x).mul ((hid.neg.add_const ((Real.pi : ℂ) / 2)).add_const Complex.I))).div_const 8
  convert hd using 1
  · rfl
  · apply Complex.ext
    · simp [cell, phase, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re, Real.sin_two_mul,
        Real.cos_two_mul, pow_two]
      ring
    · have hcos : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
        rw [Real.cos_two_mul]
        nlinarith [Real.sin_sq_add_cos_sq x]
      simp [cell, phase, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re, Real.sin_two_mul,
        hcos, pow_two]
      ring

theorem integral_resonant :
    (∫ x in (0 : ℝ)..Real.pi, phase (-x) * (cell x : ℂ)) = 0 := by
  have hI : IntervalIntegrable (fun x : ℝ => phase (-x) * (cell x : ℂ))
      volume 0 Real.pi := by
    exact ((phase_continuous.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp cell_continuous)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => resonantPrimitive_hasDerivAt x) hI]
  have hp : phase (-2 * Real.pi) = 1 := by
    convert phase_int_period (-1) using 1
    congr 1
    norm_num
  simp only [resonantPrimitive, mul_zero, phase_zero, hp]
  push_cast
  ring

theorem integral_negative_resonant :
    (∫ x in (0 : ℝ)..Real.pi, phase x * (cell x : ℂ)) = 0 := by
  have h := congrArg star integral_resonant
  rw [Complex.star_def, ← intervalIntegral.intervalIntegral_conj] at h
  have hphase (x : ℝ) : conj (phase (-x)) = phase x := by
    change star (phase (-x)) = phase x
    rw [← phase_neg, neg_neg]
  simpa only [map_mul, Complex.star_def, Complex.conj_ofReal,
    hphase, map_zero] using h

def coefficient (k : ℤ) : ℝ :=
  if k = 0 ∨ k = -1 then 0 else 1 / (2 * denominator k)

def twistedCell (x : ℝ) : ℂ := phase (-x) * (cell x : ℂ)

theorem twistedCell_continuous : Continuous twistedCell := by
  exact (phase_continuous.comp (by fun_prop)).mul
    (Complex.continuous_ofReal.comp cell_continuous)

theorem twistedCell_endpoints : twistedCell 0 = twistedCell Real.pi := by
  simp only [twistedCell, neg_zero, phase_zero, cell_zero, cell_pi, phase_neg, phase_pi]
  norm_num

def twistedKernel : C(AddCircle Real.pi, ℂ) :=
  ⟨liftIoc Real.pi 0 twistedCell,
    liftIoc_zero_continuous twistedCell_endpoints twistedCell_continuous.continuousOn⟩

theorem circle_character (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle Real.pi) = phase (2 * (k : ℝ) * x) := by
  rw [fourier_coe_apply, phase_eq_exp]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero] <;> ring

theorem twisted_character (k : ℤ) (x : ℝ) :
    fourier (-k) (x : AddCircle Real.pi) * twistedCell x =
      phase (-frequency k * x) * (cell x : ℂ) := by
  rw [circle_character]
  unfold twistedCell
  rw [← mul_assoc, ← ResidualTrig.phase_add]
  congr 2
  unfold frequency
  push_cast
  ring

theorem twistedKernel_coefficient (k : ℤ) :
    fourierCoeff twistedKernel k = (coefficient k : ℂ) := by
  change fourierCoeff (liftIoc Real.pi 0 twistedCell) k = _
  rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, smul_eq_mul, Complex.real_smul]
  have hperiod (x : ℝ) : @fourier (0 + Real.pi - 0) (-k) (x : AddCircle (0 + Real.pi - 0)) =
      @fourier Real.pi (-k) (x : AddCircle Real.pi) :=
    congrArg (fun p : ℝ => @fourier p (-k) (x : AddCircle p)) (by ring)
  simp_rw [hperiod]
  simp_rw [twisted_character]
  by_cases h₀ : k = 0
  · subst k
    simp only [frequency, Int.cast_zero, mul_zero, add_zero, neg_mul, one_mul,
      integral_resonant, mul_zero, coefficient, true_or, if_true, Complex.ofReal_zero]
  · by_cases h₁ : k = -1
    · subst k
      norm_num only [frequency, Int.cast_neg, Int.cast_one, mul_neg_one,
        show (1 : ℝ) + -2 = -1 by norm_num, neg_neg, one_mul]
      rw [integral_negative_resonant]
      simp [coefficient]
    · rw [integral_nonresonant k h₀ h₁]
      simp only [coefficient, h₀, h₁, or_self, if_false]
      have hd := denominator_ne_zero h₀ h₁
      push_cast
      field_simp [Real.pi_ne_zero, hd]

theorem coefficient_nat_succ (k : ℕ) :
    coefficient (k + 1 : ℕ) = 1 / (2 * (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)) := by
  have h₀ : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have h₁ : ((k + 1 : ℕ) : ℤ) ≠ -1 := by omega
  simp only [coefficient, h₀, h₁, or_self, if_false, denominator, frequency]
  push_cast
  congr 2
  ring

theorem coefficient_reflected (k : ℕ) : coefficient (-(k + 1 : ℤ)) = coefficient k := by
  by_cases hk : k = 0
  · subst k
    norm_num [coefficient]
  · have h₀ : (k : ℤ) ≠ 0 := by exact_mod_cast hk
    have h₁ : (k : ℤ) ≠ -1 := by omega
    have h₂ : -(k + 1 : ℤ) ≠ 0 := by omega
    have h₃ : -(k + 1 : ℤ) ≠ -1 := by omega
    simp only [coefficient, h₀, h₁, h₂, h₃, or_self, if_false,
      denominator, frequency]
    push_cast
    congr 2
    ring

theorem coefficients_summable : Summable coefficient := by
  have hp : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by omega))
  have hs : Summable (fun k : ℕ => coefficient (k + 1 : ℕ)) := by
    apply Summable.of_nonneg_of_le _ _ hp
    · intro k
      rw [coefficient_nat_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hd : 0 < (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1) := by
        push_cast
        nlinarith
      exact (one_div_pos.mpr (mul_pos (by norm_num) hd)).le
    · intro k
      rw [coefficient_nat_succ]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
  have hn : Summable (fun k : ℕ => coefficient k) := (summable_nat_add_iff 1).mp hs
  apply Summable.of_nat_of_neg_add_one hn
  simpa only [coefficient_reflected] using hn

theorem twistedKernel_coefficients_summable : Summable (fourierCoeff twistedKernel) := by
  have hc : Summable (fun k : ℤ => (coefficient k : ℂ)) :=
    Complex.summable_ofReal.mpr coefficients_summable
  rw [show fourierCoeff twistedKernel = (fun k => (coefficient k : ℂ)) from
    funext twistedKernel_coefficient]
  exact hc

def complexValue (x : ℝ) : ℂ := phase x * twistedKernel (x : AddCircle Real.pi)
def value (x : ℝ) : ℝ := (complexValue x).re
def kernel (x : ℝ) : ℝ := value x / Real.pi

theorem complexValue_continuous : Continuous complexValue := by
  exact phase_continuous.mul (twistedKernel.continuous.comp (AddCircle.continuous_mk' _))

theorem complexValue_eq_cell {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    complexValue x = (cell x : ℂ) := by
  have hlift : twistedKernel (x : AddCircle Real.pi) = twistedCell x := by
    by_cases hx₀ : x = 0
    · subst x
      change liftIoc Real.pi 0 twistedCell (0 : AddCircle Real.pi) = _
      rw [← AddCircle.coe_period Real.pi,
        liftIoc_coe_apply (show Real.pi ∈ Ioc 0 (0 + Real.pi) by
          exact ⟨Real.pi_pos, by simp⟩)]
      exact twistedCell_endpoints.symm
    · change liftIoc Real.pi 0 twistedCell (x : AddCircle Real.pi) = _
      exact liftIoc_coe_apply ⟨lt_of_le_of_ne hx.1 (Ne.symm hx₀), by simpa using hx.2⟩
  unfold complexValue
  rw [hlift, twistedCell, ← mul_assoc, phase_mul_neg, one_mul]

theorem complexValue_hasSum (x : ℝ) :
    HasSum (fun k : ℤ => (coefficient k : ℂ) * phase (frequency k * x)) (complexValue x) := by
  have h := (has_pointwise_sum_fourier_series_of_summable
    twistedKernel_coefficients_summable (x : AddCircle Real.pi)).mul_left (phase x)
  convert h using 1
  · funext k
    rw [twistedKernel_coefficient, smul_eq_mul, circle_character]
    rw [show frequency k * x = x + 2 * (k : ℝ) * x by unfold frequency; ring,
      ResidualTrig.phase_add]
    ring
  · rfl

/-- The absolutely convergent, positive odd-frequency series at every real
argument. This is the full kernel, with no unproved alias summation premise. -/
theorem value_hasSum (x : ℝ) :
    HasSum (fun k : ℕ => Real.cos (((2 * k + 3 : ℕ) : ℝ) * x) /
      (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)) (value x) := by
  have h := Complex.hasSum_re (complexValue_hasSum x).nat_add_neg_add_one
  have hpair (k : ℕ) :
      (((coefficient (k : ℤ) : ℂ) * phase (frequency (k : ℤ) * x) +
        (coefficient (-(k + 1 : ℤ)) : ℂ) * phase (frequency (-(k + 1 : ℤ)) * x))).re =
          2 * coefficient k * Real.cos (((2 * k + 1 : ℕ) : ℝ) * x) := by
    rw [coefficient_reflected]
    have he : frequency (-(k + 1 : ℤ)) * x = -(frequency (k : ℤ) * x) := by
      unfold frequency
      push_cast
      ring
    rw [he, phase_neg]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.star_def, Complex.conj_re, phase]
    have hf : frequency (k : ℤ) = ((2 * k + 1 : ℕ) : ℝ) := by
      unfold frequency
      push_cast
      ring
    rw [hf]
    ring
  simp_rw [hpair] at h
  have hs := (hasSum_nat_add_iff' 1).mpr h
  have hc₀ : coefficient 0 = 0 := by simp [coefficient]
  simp only [Finset.sum_range_one, Nat.cast_zero, hc₀,
    mul_zero, zero_mul, sub_zero] at hs
  convert hs using 1
  · funext k
    rw [coefficient_nat_succ]
    have hd : (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1) ≠ 0 := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith
    have he : ((2 * (k + 1) + 1 : ℕ) : ℝ) = ((2 * k + 3 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [he]
    field_simp [hd] <;> ring
  · rfl

/-- The requested closed form on the complete interval, including 0 and π. -/
theorem cell_hasSum {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    HasSum (fun k : ℕ => Real.cos (((2 * k + 3 : ℕ) : ℝ) * x) /
      (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1))
        ((Real.cos x + (2 * x - Real.pi) * Real.sin x) / 4) := by
  simpa only [value, complexValue_eq_cell hx, Complex.ofReal_re, cell] using value_hasSum x

theorem value_eq_cell {x : ℝ} (hx : x ∈ Icc 0 Real.pi) : value x = cell x := by
  simp only [value, complexValue_eq_cell hx, Complex.ofReal_re]

theorem value_neg (x : ℝ) : value (-x) = value x := by
  have h := value_hasSum (-x)
  simp only [mul_neg, Real.cos_neg] at h
  exact h.unique (value_hasSum x)

theorem zero_hasSum :
    HasSum (fun k : ℕ => 1 / (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)) (1 / 4 : ℝ) := by
  simpa only [mul_zero, Real.cos_zero, Real.sin_zero, mul_zero, add_zero] using
    cell_hasSum (x := 0) ⟨le_rfl, Real.pi_pos.le⟩

@[simp] theorem zero : value 0 = 1 / 4 := by
  simp only [value, complexValue_eq_cell ⟨le_rfl, Real.pi_pos.le⟩,
    cell_zero, Complex.ofReal_re]

end Linderholm.OddGreen
