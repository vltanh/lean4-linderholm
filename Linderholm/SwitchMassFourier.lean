/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SwitchPrimitive
public import Linderholm.SwitchPotentialBounds

/-!
# Exact Fourier algebra of the antipodal switch masses

The coefficients are the finite Fourier sums of the actual switch locations.
Signed aliasing, conjugacy, the imaginary seventh coefficient, and finite
Fourier inversion are proved directly. These statements apply to every
real seven-vector, including the actual cell integrals.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Linderholm.SwitchMass

open ResidualTrig (phase)
open BlochGreen (phase_zero phase_neg phase_int_period)
open SwitchPrimitive (switch)

def coefficient (m : Fin 7 → ℝ) (n : ℤ) : ℂ :=
  (2 / Real.pi : ℂ) * ∑ j : Fin 7,
    (m j : ℂ) * phase (-(n : ℝ) * switch j.val)

def amplitude (m : Fin 7 → ℝ) (n : ℤ) : ℝ := ‖coefficient m n‖

def bodyMasses (K : ConvexBody) (j : Fin 7) : ℝ := SwitchPrimitive.mass K j.val

theorem phase_fourteen_switch (j : Fin 7) : phase (14 * switch j.val) = -1 := by
  have he : 14 * switch j.val = (j.val : ℝ) * (2 * Real.pi) + Real.pi := by
    unfold switch heptagonP heptagonL
    ring
  rw [he, ResidualTrig.phase_add]
  have hi := phase_int_period (j.val : ℤ)
  norm_cast at hi
  rw [hi, one_mul]
  apply Complex.ext <;> simp [phase]

theorem phase_neg_fourteen_switch (j : Fin 7) : phase (-14 * switch j.val) = -1 := by
  rw [show -14 * switch j.val = -(14 * switch j.val) by ring, phase_neg, phase_fourteen_switch]
  simp

theorem coefficient_add_fourteen (m : Fin 7 → ℝ) (n : ℤ) :
    coefficient m (n + 14) = -coefficient m n := by
  have he (j : Fin 7) : -((n + 14 : ℤ) : ℝ) * switch j.val =
      -(n : ℝ) * switch j.val + -14 * switch j.val := by push_cast; ring
  simp only [coefficient, he, ResidualTrig.phase_add, phase_neg_fourteen_switch,
    mul_one, mul_neg, Finset.sum_neg_distrib]

theorem coefficient_neg (m : Fin 7 → ℝ) (n : ℤ) : coefficient m (-n) = star (coefficient m n) := by
  simp only [coefficient, Int.cast_neg, neg_neg, Complex.star_def, map_mul, map_sum,
    map_div₀, Complex.conj_ofReal, Complex.conj_ofNat]
  simp only [neg_mul, phase_neg, Complex.star_def, Complex.conj_conj]

theorem coefficient_fourteen_sub (m : Fin 7 → ℝ) (n : ℤ) :
    coefficient m (14 - n) = -star (coefficient m n) := by
  rw [show 14 - n = -n + 14 by ring, coefficient_add_fourteen, coefficient_neg]

theorem amplitude_add_fourteen (m : Fin 7 → ℝ) (n : ℤ) : amplitude m (n + 14) = amplitude m n := by
  simp only [amplitude, coefficient_add_fourteen, norm_neg]

theorem amplitude_alias (m : Fin 7 → ℝ) (n k : ℤ) : amplitude m (n + 14 * k) = amplitude m n := by
  have hp : Function.Periodic (amplitude m) 14 := amplitude_add_fourteen m
  have h := hp.int_mul k n
  change amplitude m (n + k * 14) = amplitude m n at h
  simpa only [mul_comm k (14 : ℤ)] using h

theorem amplitude_neg (m : Fin 7 → ℝ) (n : ℤ) : amplitude m (-n) = amplitude m n := by
  simp only [amplitude, coefficient_neg, norm_star]

theorem amplitude_fourteen_sub (m : Fin 7 → ℝ) (n : ℤ) : amplitude m (14 - n) = amplitude m n := by
  simp only [amplitude, coefficient_fourteen_sub, norm_neg, norm_star]

theorem coefficient_seven_re (m : Fin 7 → ℝ) : (coefficient m 7).re = 0 := by
  have h := congrArg Complex.re (coefficient_fourteen_sub m 7)
  norm_num only [show (14 : ℤ) - 7 = 7 by norm_num, Complex.neg_re, Complex.star_def,
    Complex.conj_re] at h
  linarith

theorem amplitude_nonneg (m : Fin 7 → ℝ) (n : ℤ) : 0 ≤ amplitude m n := norm_nonneg _

theorem coefficient_norm_le (m : Fin 7 → ℝ) (n : ℤ) :
    amplitude m n ≤ (2 / Real.pi) * ∑ j : Fin 7, |m j| := by
  have h := norm_sum_le (s := Finset.univ)
    (f := fun j : Fin 7 => (m j : ℂ) * phase (-(n : ℝ) * switch j.val))
  simp only [norm_mul, SwitchPotential.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  unfold amplitude coefficient
  rw [norm_mul]
  have hc : ‖(2 / Real.pi : ℂ)‖ = 2 / Real.pi := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem switch_difference (j k : Fin 7) :
    switch j.val - switch k.val = ((j.val : ℝ) - (k.val : ℝ)) * heptagonP := by
  unfold switch
  ring

theorem odd_character_orthogonality (j k : Fin 7) :
    (∑ r : Fin 7, phase (((2 * r.val + 1 : ℕ) : ℝ) * (switch j.val - switch k.val))) =
      if j = k then (7 : ℂ) else 0 := by
  have he (r : Fin 7) :
      phase (((2 * r.val + 1 : ℕ) : ℝ) * (switch j.val - switch k.val)) =
        phase (switch j.val - switch k.val) *
          SevenPointConvolution.root ((j.val : ℤ) - (k.val : ℤ)) ^ r.val := by
    rw [SevenPointConvolution.root, ← ResidualTrig.phase_nat_mul, ← ResidualTrig.phase_add]
    congr 1
    rw [switch_difference]
    unfold heptagonP
    push_cast
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, SevenPointConvolution.root_sum]
  by_cases hjk : j = k
  · subst k
    simp [phase_zero]
  · have hmod : ((j.val : ℤ) - (k.val : ℤ)) % 7 ≠ 0 := by
      have hj := j.isLt
      have hk := k.isLt
      have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      omega
    simp only [hmod, if_false, mul_zero, hjk]

/-- The exact seven-point inversion, before pairing conjugate modes. -/
theorem inversion_complex (m : Fin 7 → ℝ) (j : Fin 7) :
    (m j : ℂ) = (Real.pi / 14 : ℂ) * ∑ r : Fin 7,
      coefficient m (2 * r.val + 1) * phase (((2 * r.val + 1 : ℕ) : ℝ) * switch j.val) := by
  have he (r k : Fin 7) :
      phase (-((2 * r.val + 1 : ℕ) : ℝ) * switch k.val) *
        phase (((2 * r.val + 1 : ℕ) : ℝ) * switch j.val) =
          phase (((2 * r.val + 1 : ℕ) : ℝ) * (switch j.val - switch k.val)) := by
    rw [← ResidualTrig.phase_add]
    congr 1
    ring
  have hs : (∑ r : Fin 7, coefficient m (2 * r.val + 1) *
      phase (((2 * r.val + 1 : ℕ) : ℝ) * switch j.val)) =
        (2 / Real.pi : ℂ) * ∑ k : Fin 7, (m k : ℂ) *
          (∑ r : Fin 7, phase (((2 * r.val + 1 : ℕ) : ℝ) * (switch j.val - switch k.val))) := by
    have hr (r : Fin 7) : coefficient m (2 * r.val + 1) *
        phase (((2 * r.val + 1 : ℕ) : ℝ) * switch j.val) =
          (2 / Real.pi : ℂ) * ∑ k : Fin 7, (m k : ℂ) *
            phase (((2 * r.val + 1 : ℕ) : ℝ) * (switch j.val - switch k.val)) := by
      unfold coefficient
      push_cast
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_assoc]
      have hk := he r k
      push_cast at hk
      exact congrArg ((m k : ℂ) * ·) hk
    simp_rw [hr]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum]
  rw [hs]
  simp_rw [odd_character_orthogonality]
  have hdiag : (∑ k : Fin 7, (m k : ℂ) * if j = k then (7 : ℂ) else 0) = 7 * (m j : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hkj
      simp [Ne.symm hkj]
    · simp
  rw [hdiag]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt Real.pi_pos)
  field_simp [hπ]
  <;> ring

theorem paired_mode (m : Fin 7 → ℝ) (n : ℤ) (j : Fin 7) :
    coefficient m (14 - n) * phase (((14 - n : ℤ) : ℝ) * switch j.val) =
      star (coefficient m n * phase ((n : ℝ) * switch j.val)) := by
  have he : (((14 - n : ℤ) : ℝ) * switch j.val) =
      14 * switch j.val + -((n : ℝ) * switch j.val) := by push_cast; ring
  rw [coefficient_fourteen_sub, he, ResidualTrig.phase_add, phase_fourteen_switch, phase_neg]
  rw [Complex.star_def, map_mul]
  ring

/-- The self-conjugate seventh class has exactly half the ordinary modal
weight. This factor is retained in both energy and derivative estimates. -/
theorem inversion_real (m : Fin 7 → ℝ) (j : Fin 7) :
    m j = (Real.pi / 7) *
      ((coefficient m 1 * phase (switch j.val)).re +
       (coefficient m 3 * phase (3 * switch j.val)).re +
       (coefficient m 5 * phase (5 * switch j.val)).re) +
      (Real.pi / 14) * (coefficient m 7 * phase (7 * switch j.val)).re := by
  have h := congrArg Complex.re (inversion_complex m j)
  have hπ : (Real.pi / 14 : ℂ) = ((Real.pi / 14 : ℝ) : ℂ) := by push_cast; rfl
  have hscalar (w : ℂ) : (((Real.pi / 14 : ℝ) : ℂ) * w).re = (Real.pi / 14) * w.re := by simp
  rw [Complex.ofReal_re, hπ, hscalar] at h
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_add, Int.cast_mul,
    Int.cast_one, Int.cast_ofNat, zero_add, mul_zero, one_mul, add_zero,
    Complex.add_re, Complex.zero_re] at h
  have h1 := congrArg Complex.re (paired_mode m 1 j)
  have h3 := congrArg Complex.re (paired_mode m 3 j)
  have h5 := congrArg Complex.re (paired_mode m 5 j)
  norm_num only [Int.reduceSub, Complex.star_def, Complex.conj_re, Int.cast_ofNat, one_mul] at h1 h3 h5
  rw [h1, h3, h5] at h
  linear_combination h

theorem mass_abs_le_amplitudes (m : Fin 7 → ℝ) (j : Fin 7) :
    |m j| ≤ (Real.pi / 7) *
      (amplitude m 1 + amplitude m 3 + amplitude m 5 + amplitude m 7 / 2) := by
  have hb (n : ℤ) : |(coefficient m n * phase ((n : ℝ) * switch j.val)).re| ≤ amplitude m n := by
    exact (Complex.abs_re_le_norm _).trans_eq (by
      rw [norm_mul, SwitchPotential.norm_phase, mul_one]
      rfl)
  rw [inversion_real m j]
  have hsum := abs_add_le
    ((Real.pi / 7) * ((coefficient m 1 * phase (switch j.val)).re +
      (coefficient m 3 * phase (3 * switch j.val)).re + (coefficient m 5 * phase (5 * switch j.val)).re))
    ((Real.pi / 14) * (coefficient m 7 * phase (7 * switch j.val)).re)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 7),
    abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 14)] at hsum
  have hthree : |(coefficient m 1 * phase (switch j.val)).re +
      (coefficient m 3 * phase (3 * switch j.val)).re + (coefficient m 5 * phase (5 * switch j.val)).re| ≤
        amplitude m 1 + amplitude m 3 + amplitude m 5 := by
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (by simpa using hb 1) (by simpa using hb 3))) (by simpa using hb 5))
  have hm := mul_le_mul_of_nonneg_left hthree (by positivity : (0 : ℝ) ≤ Real.pi / 7)
  have h7 := mul_le_mul_of_nonneg_left (hb 7) (by positivity : (0 : ℝ) ≤ Real.pi / 14)
  norm_num only [Int.cast_ofNat] at h7
  nlinarith only [hsum, hm, h7]

end Linderholm.SwitchMass
