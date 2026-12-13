module

public import Linderholm.TrueResidualBounds
public import Linderholm.AnalyticBounds

@[expose] public section

/-!
# Trigonometric meaning of the residual polynomial certificate

This uncompiled draft proves equation (B14), including its cross-term sign,
from the actual sine and cosine functions. It then transfers the already
proved coefficient-box certificate to the norm of the trigonometric residual.
The coefficients are arbitrary real numbers in the stated boxes. Identifying
them with the Bloch interpolant and proving their numerical enclosures are
separate obligations; neither is silently assumed to be a finished theorem.
-/

noncomputable section

namespace Linderholm.ResidualTrig

open Linderholm.Certificate Linderholm.TrueResidual

/-- The unit complex number at a real angle. -/
def phase (u : ℝ) : ℂ := ⟨Real.cos u, Real.sin u⟩

theorem phase_add (u v : ℝ) : phase (u + v) = phase u * phase v := by
  apply Complex.ext <;>
    simp [phase, Real.cos_add, Real.sin_add, Complex.mul_re, Complex.mul_im] <;>
    ring

theorem phase_nat_mul (n : ℕ) (u : ℝ) :
    phase ((n : ℝ) * u) = phase u ^ n := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

theorem phase_eq_tan_mul_cos (u : ℝ) (hc : Real.cos u ≠ 0) :
    phase u = (⟨1, Real.tan u⟩ : ℂ) * (Real.cos u : ℂ) := by
  apply Complex.ext
  · simp [phase]
  · simp [phase, Real.tan_eq_sin_div_cos, hc]

/-- This is only a polynomial expansion, for the five harmonics used below.
The seventh is included for the right-hand side of the residual bound. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem binomial_components (n : ℕ)
    (hn : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11) (x : ℝ) :
    (⟨1, x⟩ : ℂ) ^ n =
      ⟨realBinomialValue n x, imagBinomialValue n x⟩ := by
  rcases hn with rfl | rfl | rfl | rfl | rfl
  all_goals
    apply Complex.ext <;>
      norm_num [realBinomialValue, imagBinomialValue, powerSum,
        realBinomialCoefficient, imagBinomialCoefficient,
        Finset.sum_range_succ, Nat.choose, pow_succ,
        Complex.mul_re, Complex.mul_im] <;> ring

theorem binomial_tan_components (n : ℕ)
    (hn : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11)
    (u : ℝ) (hc : Real.cos u ≠ 0) :
    realBinomialValue n (Real.tan u) =
        Real.cos ((n : ℝ) * u) / Real.cos u ^ n ∧
      imagBinomialValue n (Real.tan u) =
        Real.sin ((n : ℝ) * u) / Real.cos u ^ n := by
  have heq : phase ((n : ℝ) * u) =
      (⟨realBinomialValue n (Real.tan u),
          imagBinomialValue n (Real.tan u)⟩ : ℂ) *
        ((Real.cos u : ℂ) ^ n) := by
    rw [phase_nat_mul, phase_eq_tan_mul_cos u hc, mul_pow,
      binomial_components n hn]
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [phase, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] at hre him
  exact ⟨(eq_div_iff (pow_ne_zero n hc)).mpr hre.symm,
    (eq_div_iff (pow_ne_zero n hc)).mpr him.symm⟩

theorem one_add_tan_sq (u : ℝ) (hc : Real.cos u ≠ 0) :
    1 + Real.tan u ^ 2 = 1 / Real.cos u ^ 2 := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  nlinarith [Real.sin_sq_add_cos_sq u]

/-- The sign in the target exponential is negative, so the imaginary
component of the residual contains `+ sin (n*u)`. -/
def residual (n : ℕ) (cr ci dr di u : ℝ) : ℂ :=
  (⟨cr, ci⟩ : ℂ) * (Real.cos u : ℂ) +
    (⟨dr, di⟩ : ℂ) * (Real.sin u : ℂ) - phase (-((n : ℝ) * u))

theorem residual_norm_sq (n : ℕ) (cr ci dr di u : ℝ) :
    ‖residual n cr ci dr di u‖ ^ 2 =
      (cr * Real.cos u + dr * Real.sin u) ^ 2 +
      (ci * Real.cos u + di * Real.sin u) ^ 2 + 1 -
      2 * ((cr * Real.cos u + dr * Real.sin u) *
          Real.cos ((n : ℝ) * u) -
        (ci * Real.cos u + di * Real.sin u) *
          Real.sin ((n : ℝ) * u)) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [residual, phase, Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add,
    Real.cos_neg, Real.sin_neg]
  nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * u)]

theorem residual_harmonic_cases (h : Fin 4) :
    residualHarmonic h = 3 ∨ residualHarmonic h = 5 ∨
      residualHarmonic h = 7 ∨ residualHarmonic h = 9 ∨
      residualHarmonic h = 11 := by
  fin_cases h <;> norm_num [residualHarmonic]

/-- Exact tangent substitution for the true, unrounded components of C,D.
It holds for every angle with nonzero cosine, so there is no endpoint loss
at the central zero and no dependence on an approximate angle. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem polynomial_eq_scaled_residual (h : Fin 4)
    (cr ci dr di u : ℝ) (hc : Real.cos u ≠ 0) :
    residualExpression h cr ci dr di (Real.tan u) =
      (1 + Real.tan u ^ 2) ^ 7 *
        ((residualAmplitude h : ℝ) ^ 2 * Real.sin (7 * u) ^ 2 -
          ‖residual (residualHarmonic h) cr ci dr di u‖ ^ 2) := by
  have hseven := binomial_tan_components 7 (by simp) u hc
  have hn := binomial_tan_components (residualHarmonic h)
    (residual_harmonic_cases h) u hc
  rw [residual_norm_sq]
  simp only [residualExpression]
  simp only [hseven.2, hn.1, hn.2, one_add_tan_sq u hc,
    Real.tan_eq_sin_div_cos]
  fin_cases h <;>
    norm_num [residualHarmonic, residualAmplitude] <;>
    field_simp [hc] <;> ring

theorem residual_amplitude_nonneg (h : Fin 4) :
    (0 : ℝ) ≤ (residualAmplitude h : ℝ) := by
  fin_cases h <;> norm_num [residualAmplitude]

/-- The coefficient-box theorem now bounds the actual trigonometric norm.
Only the explicit component boxes and the true tangent interval are inputs. -/
theorem residual_norm_le (h piece : Fin 4) (cr ci dr di u : ℝ)
    (hc : Real.cos u ≠ 0)
    (hcentral : piece = 0 → cr = 1 ∧ ci = 0 ∧ dr = 0)
    (hcr : |cr - ((residualCenter h piece).reC : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hci : |ci - ((residualCenter h piece).imC : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hdr : |dr - ((residualCenter h piece).reD : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hdi : |di - ((residualCenter h piece).imD : ℝ)| ≤ (1 / 100000000 : ℝ))
    (htan : Real.tan u ∈ Set.Icc (residualIntervalLower piece : ℝ)
      (residualIntervalUpper piece : ℝ)) :
    ‖residual (residualHarmonic h) cr ci dr di u‖ ≤
      (residualAmplitude h : ℝ) * |Real.sin (7 * u)| := by
  have hp := true_residual_polynomial_nonneg h piece cr ci dr di
    (Real.tan u) hcentral hcr hci hdr hdi htan
  rw [polynomial_eq_scaled_residual h cr ci dr di u hc] at hp
  have hf : 0 < (1 + Real.tan u ^ 2) ^ 7 :=
    pow_pos (by nlinarith [sq_nonneg (Real.tan u)]) _
  have hdiff : 0 ≤ (residualAmplitude h : ℝ) ^ 2 *
      Real.sin (7 * u) ^ 2 -
      ‖residual (residualHarmonic h) cr ci dr di u‖ ^ 2 := by
    exact nonneg_of_mul_nonneg_left hp hf
  apply Analytic.le_of_sq_le_sq_right
    (mul_nonneg (residual_amplitude_nonneg h) (abs_nonneg _))
  rw [mul_pow, sq_abs]
  linarith

/-- The positive Bloch half-cell has nonnegative sine on the right-hand side. -/
theorem residual_norm_le_on_half_cell (h piece : Fin 4) (cr ci dr di u : ℝ)
    (hu : u ∈ Set.Icc 0 (Real.pi / 14))
    (hcentral : piece = 0 → cr = 1 ∧ ci = 0 ∧ dr = 0)
    (hcr : |cr - ((residualCenter h piece).reC : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hci : |ci - ((residualCenter h piece).imC : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hdr : |dr - ((residualCenter h piece).reD : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hdi : |di - ((residualCenter h piece).imD : ℝ)| ≤ (1 / 100000000 : ℝ))
    (htan : Real.tan u ∈ Set.Icc (residualIntervalLower piece : ℝ)
      (residualIntervalUpper piece : ℝ)) :
    ‖residual (residualHarmonic h) cr ci dr di u‖ ≤
      (residualAmplitude h : ℝ) * Real.sin (7 * u) := by
  have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hu.1], by linarith [Real.pi_pos, hu.2]⟩
  have hs : 0 ≤ Real.sin (7 * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1])
      (by linarith [Real.pi_pos, hu.2])
  simpa only [abs_of_nonneg hs] using
    residual_norm_le h piece cr ci dr di u hc.ne' hcentral hcr hci hdr hdi htan

end Linderholm.ResidualTrig
