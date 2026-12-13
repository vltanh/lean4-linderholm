module

public import Linderholm.ResidualCoefficients
public import Linderholm.ResidualRecovery
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# The actual Bloch Green kernel and its infinite Fourier series

The elementary trigonometric cell is twisted into a continuous function on
the circle of length pi/7.  Its Fourier coefficients are evaluated by an
explicit antiderivative, including both endpoint terms.  Absolute
summability then gives the everywhere convergent series (B7).

The residual harmonics have positive denominators and absolutely
summable coefficients.
-/

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Linderholm.BlochGreen

open Set MeasureTheory AddCircle
open scoped BigOperators
open ResidualTrig (phase)
open ResidualCoefficients
open IntervalCertificate

local instance : Fact (0 < heptagonP) := ⟨by unfold heptagonP; positivity⟩

theorem phase_zero : phase 0 = 1 := by
  apply Complex.ext <;> simp [phase]

theorem phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  apply Complex.ext <;> simp [phase]

theorem phase_neg_mul (x : ℝ) : phase (-x) * phase x = 1 := by
  rw [← ResidualTrig.phase_add]
  simp only [neg_add_cancel, phase_zero]

theorem phase_mul_neg (x : ℝ) : phase x * phase (-x) = 1 := by
  rw [mul_comm]
  exact phase_neg_mul x

theorem phase_eq_exp (x : ℝ) : phase x = Complex.exp ((x : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp only [phase, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem phase_continuous : Continuous phase := by
  have he : phase = fun x : ℝ => (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
    funext x
    apply Complex.ext <;> simp only [phase, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero]
  rw [he]
  fun_prop

theorem phase_hasDerivAt (x : ℝ) :
    HasDerivAt phase (Complex.I * phase x) x := by
  have he : phase = fun x : ℝ => (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
    funext x
    apply Complex.ext <;> simp only [phase, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero]
  rw [he]
  convert (Real.hasDerivAt_cos x).ofReal_comp.add
    ((Real.hasDerivAt_sin x).ofReal_comp.const_mul Complex.I) using 1
  apply Complex.ext <;> simp [phase, Complex.mul_re, Complex.mul_im] <;> ring

theorem phase_scaled_hasDerivAt (m x : ℝ) :
    HasDerivAt (fun y : ℝ => phase (-m * y))
      (-Complex.I * (m : ℂ) * phase (-m * x)) x := by
  have hx : HasDerivAt (fun y : ℝ => -m * y) (-m) x := by
    simpa using (hasDerivAt_id x).const_mul (-m)
  convert (phase_hasDerivAt (-m * x)).scomp x hx using 1
  · rfl
  · simp only [Complex.real_smul]
    push_cast
    ring

theorem phase_int_period (k : ℤ) : phase ((k : ℝ) * (2 * Real.pi)) = 1 := by
  apply Complex.ext
  · simp [phase]
  · simpa [phase] using Real.sin_int_mul_two_pi_sub (0 : ℝ) k

def gap (n : ℕ) : ℝ := Real.cos heptagonP - Real.cos ((n : ℝ) * heptagonP)

def greenA (n : ℕ) : ℝ := heptagonP * Real.sin heptagonP / (2 * gap n)

def greenB (n : ℕ) : ℂ :=
  ⟨-heptagonP / 2,
    heptagonP * Real.sin ((n : ℝ) * heptagonP) / (2 * gap n)⟩

def cell (n : ℕ) (x : ℝ) : ℂ :=
  (greenA n : ℂ) * (Real.cos x : ℂ) + greenB n * (Real.sin x : ℂ)

def cellDerivative (n : ℕ) (x : ℝ) : ℂ :=
  -(greenA n : ℂ) * (Real.sin x : ℂ) + greenB n * (Real.cos x : ℂ)

theorem cell_continuous (n : ℕ) : Continuous (cell n) := by
  unfold cell
  fun_prop

theorem cellDerivative_continuous (n : ℕ) : Continuous (cellDerivative n) := by
  unfold cellDerivative
  fun_prop

theorem cell_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (cell n) (cellDerivative n x) x := by
  convert ((Real.hasDerivAt_cos x).ofReal_comp.const_mul (greenA n : ℂ)).add
    ((Real.hasDerivAt_sin x).ofReal_comp.const_mul (greenB n)) using 1
  · rfl
  · unfold cellDerivative
    push_cast
    ring

theorem cellDerivative_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (cellDerivative n) (-cell n x) x := by
  convert ((Real.hasDerivAt_sin x).ofReal_comp.const_mul (-(greenA n : ℂ))).add
    ((Real.hasDerivAt_cos x).ofReal_comp.const_mul (greenB n)) using 1
  · rfl
  · unfold cell
    push_cast
    ring

theorem cell_zero (n : ℕ) : cell n 0 = (greenA n : ℂ) := by simp [cell]
theorem cellDerivative_zero (n : ℕ) : cellDerivative n 0 = greenB n := by
  simp [cellDerivative]

/-- Exact continuity at the two ends of a Bloch cell. -/
theorem cell_endpoint (n : ℕ) (hn : gap n ≠ 0) :
    cell n heptagonP = phase ((n : ℝ) * heptagonP) * (greenA n : ℂ) := by
  apply Complex.ext
  all_goals
    simp only [cell, greenA, greenB, phase, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    field_simp [hn] <;> unfold gap <;> ring

/-- The derivative jump across the cell is exactly minus the cell length. -/
theorem cellDerivative_endpoint (n : ℕ) (hn : gap n ≠ 0) :
    cellDerivative n heptagonP =
      phase ((n : ℝ) * heptagonP) * (greenB n + (heptagonP : ℂ)) := by
  have h₁ := Real.sin_sq_add_cos_sq heptagonP
  have h₂ := Real.sin_sq_add_cos_sq ((n : ℝ) * heptagonP)
  have h₁' := congrArg (fun y : ℝ => heptagonP * y) h₁
  have h₂' := congrArg (fun y : ℝ => heptagonP * y) h₂
  apply Complex.ext
  all_goals
    simp only [cellDerivative, greenA, greenB, phase, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    field_simp [hn]
    unfold gap
    simp only [mul_comm heptagonP (n : ℝ)]
    nlinarith [h₁', h₂']

def gapExpr (n : ℕ) : IntervalCertificate.Expr :=
  (qExpr.powExpr 2).re - (qExpr.powExpr (2 * n)).re

theorem gapExpr_value (z : ℝ) (n : ℕ) :
    IntervalCertificate.Expr.value (inputValues z) (gapExpr n) = gap n := by
  have h₁ := congrArg Complex.re (qPower_value z 2)
  have h₂ := congrArg Complex.re (qPower_value z (2 * n))
  change IntervalCertificate.Expr.value (inputValues z) (qExpr.powExpr 2).re =
    Real.cos ((2 : ℝ) * heptagonL) at h₁
  change IntervalCertificate.Expr.value (inputValues z) (qExpr.powExpr (2 * n)).re =
    Real.cos (((2 * n : ℕ) : ℝ) * heptagonL) at h₂
  simp only [gapExpr, IntervalCertificate.Expr.value_sub]
  rw [h₁, h₂]
  unfold gap heptagonP heptagonL
  push_cast
  congr 1 <;> congr 1 <;> ring

theorem residual_gap_checks :
    ∀ h : Fin 4,
      IntervalCertificate.Expr.safe inputBoxes (gapExpr (Certificate.residualHarmonic h)) = true ∧
      0 < (IntervalCertificate.Expr.bounds inputBoxes
        (gapExpr (Certificate.residualHarmonic h))).lower := by
  decide +kernel

/-- The Green denominators are nonzero for the actual four frequencies. -/
theorem residual_gap_pos (h : Fin 4) : 0 < gap (Certificate.residualHarmonic h) := by
  obtain ⟨z, hz, _⟩ := existsUnique_rootSpecification
  have hb := IntervalCertificate.Expr.bounds_sound inputBoxes (inputValues z)
    (input_values_contained hz) (gapExpr (Certificate.residualHarmonic h))
    (residual_gap_checks h).1
  rw [gapExpr_value] at hb
  have hq : ((0 : ℚ) : ℝ) <
      ((IntervalCertificate.Expr.bounds inputBoxes
        (gapExpr (Certificate.residualHarmonic h))).lower : ℝ) := by
    exact_mod_cast (residual_gap_checks h).2
  simpa only [Rat.cast_zero] using hq.trans_le hb.1

def frequency (n : ℕ) (k : ℤ) : ℝ := (n : ℝ) + 14 * (k : ℝ)
def denominator (n : ℕ) (k : ℤ) : ℝ := frequency n k ^ 2 - 1

theorem alias_endpoint (n : ℕ) (k : ℤ) :
    phase (frequency n k * heptagonP) = phase ((n : ℝ) * heptagonP) := by
  have he : frequency n k * heptagonP =
      (n : ℝ) * heptagonP + (k : ℝ) * (2 * Real.pi) := by
    unfold frequency heptagonP
    ring
  rw [he, ResidualTrig.phase_add, phase_int_period, mul_one]

theorem negative_alias_endpoint (n : ℕ) (k : ℤ) :
    phase (-frequency n k * heptagonP) * phase ((n : ℝ) * heptagonP) = 1 := by
  have he : phase (-frequency n k * heptagonP) =
      phase (-((n : ℝ) * heptagonP)) := by
    rw [neg_mul, phase_neg, alias_endpoint, ← phase_neg]
  rw [he, phase_neg_mul]

theorem denominator_pos {n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 11) (k : ℤ) :
    0 < denominator n k := by
  have hnₗ : (3 : ℝ) ≤ n := by exact_mod_cast hlo
  have hnᵤ : (n : ℝ) ≤ 11 := by exact_mod_cast hhi
  by_cases hk : 0 ≤ k
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    have hm : (3 : ℝ) ≤ frequency n k := by unfold frequency; linarith
    unfold denominator
    nlinarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hm : frequency n k ≤ (-3 : ℝ) := by unfold frequency; linarith
    unfold denominator
    nlinarith

def antiderivative (n : ℕ) (m x : ℝ) : ℂ :=
  phase (-m * x) * (cellDerivative n x + Complex.I * (m : ℂ) * cell n x) /
    ((m ^ 2 - 1 : ℝ) : ℂ)

theorem derivative_numerator_algebra (e F D : ℂ) (m : ℝ) :
    (-Complex.I * (m : ℂ) * e) * (D + Complex.I * (m : ℂ) * F) +
      e * (-F + Complex.I * (m : ℂ) * D) =
      e * F * (((m : ℂ) ^ 2) - 1) := by
  calc
    _ = e * F * (-(Complex.I ^ 2) * (m : ℂ) ^ 2 - 1) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem antiderivative_hasDerivAt (n : ℕ) (m x : ℝ) (hm : m ^ 2 - 1 ≠ 0) :
    HasDerivAt (antiderivative n m)
      (phase (-m * x) * cell n x) x := by
  have hd := ((phase_scaled_hasDerivAt m x).mul
    ((cellDerivative_hasDerivAt n x).add
      ((cell_hasDerivAt n x).const_mul (Complex.I * (m : ℂ))))).div_const
        (((m ^ 2 - 1 : ℝ) : ℂ))
  convert hd using 1
  · rfl
  · simp only [Pi.add_apply]
    rw [derivative_numerator_algebra]
    push_cast
    have hden : (m : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hm
    rw [mul_div_cancel_right₀ _ hden]

/-- The full endpoint calculation behind (B7). -/
theorem integral_cell_character (n : ℕ) (k : ℤ)
    (hgap : gap n ≠ 0) (hd : denominator n k ≠ 0) :
    (∫ x in (0 : ℝ)..heptagonP, phase (-frequency n k * x) * cell n x) =
      (heptagonP : ℂ) / (denominator n k : ℂ) := by
  have hI : IntervalIntegrable
      (fun x : ℝ => phase (-frequency n k * x) * cell n x)
      volume 0 heptagonP := by
    exact ((phase_continuous.comp (by fun_prop)).mul
      (cell_continuous n)).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => antiderivative_hasDerivAt n (frequency n k) x hd) hI
  rw [hFTC]
  simp only [antiderivative, mul_zero, phase_zero, cell_zero,
    cellDerivative_zero, one_mul, cell_endpoint n hgap,
    cellDerivative_endpoint n hgap]
  change phase (-frequency n k * heptagonP) *
      (phase ((n : ℝ) * heptagonP) * (greenB n + (heptagonP : ℂ)) +
        Complex.I * (frequency n k : ℂ) *
          (phase ((n : ℝ) * heptagonP) * (greenA n : ℂ))) /
          (denominator n k : ℂ) -
      (greenB n + Complex.I * (frequency n k : ℂ) * (greenA n : ℂ)) /
        (denominator n k : ℂ) = _
  calc
    _ = ((phase (-frequency n k * heptagonP) * phase ((n : ℝ) * heptagonP)) *
        (greenB n + (heptagonP : ℂ) +
          Complex.I * (frequency n k : ℂ) * (greenA n : ℂ)) -
        (greenB n + Complex.I * (frequency n k : ℂ) * (greenA n : ℂ))) /
          (denominator n k : ℂ) := by ring
    _ = _ := by rw [negative_alias_endpoint]; ring

/-! ## Fourier coefficients on the twisted cell -/

def twistedCell (n : ℕ) (x : ℝ) : ℂ := phase (-((n : ℝ) * x)) * cell n x

theorem twistedCell_continuous (n : ℕ) : Continuous (twistedCell n) := by
  exact (phase_continuous.comp (by fun_prop)).mul (cell_continuous n)

theorem twistedCell_endpoints (n : ℕ) (hgap : gap n ≠ 0) :
    twistedCell n 0 = twistedCell n heptagonP := by
  simp only [twistedCell, mul_zero, neg_zero, phase_zero, one_mul, cell_zero,
    cell_endpoint n hgap]
  rw [← mul_assoc, phase_neg_mul, one_mul]

def twistedKernel (n : ℕ) (hgap : gap n ≠ 0) : C(AddCircle heptagonP, ℂ) :=
  ⟨liftIoc heptagonP 0 (twistedCell n),
    liftIoc_zero_continuous (twistedCell_endpoints n hgap)
      (twistedCell_continuous n).continuousOn⟩

theorem cell_character (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle heptagonP) = phase (14 * (k : ℝ) * x) := by
  rw [fourier_coe_apply, phase_eq_exp]
  congr 1
  unfold heptagonP
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

theorem character_twistedCell (n : ℕ) (k : ℤ) (x : ℝ) :
    fourier (-k) (x : AddCircle heptagonP) * twistedCell n x =
      phase (-frequency n k * x) * cell n x := by
  rw [cell_character]
  unfold twistedCell
  rw [← mul_assoc, ← ResidualTrig.phase_add]
  congr 2
  unfold frequency
  push_cast
  ring

theorem twistedKernel_coefficient (n : ℕ) (hgap : gap n ≠ 0) (k : ℤ)
    (hd : denominator n k ≠ 0) :
    fourierCoeff (twistedKernel n hgap) k = ((1 / denominator n k : ℝ) : ℂ) := by
  change fourierCoeff (liftIoc heptagonP 0 (twistedCell n)) k = _
  rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, smul_eq_mul, Complex.real_smul]
  have hperiod (x : ℝ) : @fourier (0 + heptagonP - 0) (-k) (x : AddCircle (0 + heptagonP - 0)) =
      @fourier heptagonP (-k) (x : AddCircle heptagonP) := by
    exact congrArg (fun p : ℝ => @fourier p (-k) (x : AddCircle p)) (by ring)
  simp_rw [hperiod]
  change ((1 / heptagonP : ℝ) : ℂ) *
    (∫ x in (0 : ℝ)..heptagonP, fourier (-k) (x : AddCircle heptagonP) * twistedCell n x) = _
  simp_rw [character_twistedCell]
  rw [integral_cell_character n k hgap hd]
  have hp : heptagonP ≠ 0 := by unfold heptagonP; positivity
  push_cast
  field_simp [hp, hd]

theorem denominator_nat_lower {n : ℕ} (hlo : 3 ≤ n) (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 ≤ denominator n (k : ℤ) := by
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast hlo
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hm : (k : ℝ) + 2 ≤ frequency n (k : ℤ) := by
    unfold frequency
    push_cast
    linarith
  have hs := pow_le_pow_left₀ (show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity) hm 2
  unfold denominator
  nlinarith

theorem denominator_neg_lower {n : ℕ} (hhi : n ≤ 11) (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 ≤ denominator n (-(k + 1 : ℤ)) := by
  have hn : (n : ℝ) ≤ 11 := by exact_mod_cast hhi
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hm : (k : ℝ) + 2 ≤ -frequency n (-(k + 1 : ℤ)) := by
    unfold frequency
    push_cast
    linarith
  have hs := pow_le_pow_left₀ (show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity) hm 2
  unfold denominator
  nlinarith

/-- Absolute convergence of the entire two-sided alias family. -/
theorem denominators_summable {n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 11) :
    Summable (fun k : ℤ => 1 / denominator n k) := by
  have hp : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by omega))
  apply Summable.of_nat_of_neg_add_one
  · apply Summable.of_nonneg_of_le (fun k : ℕ => (one_div_pos.mpr
      (denominator_pos hlo hhi (k : ℤ))).le) _ hp
    intro k
    exact one_div_le_one_div_of_le (by positivity) (denominator_nat_lower hlo k)
  · apply Summable.of_nonneg_of_le (fun k : ℕ => (one_div_pos.mpr
      (denominator_pos hlo hhi (-((k : ℤ) + 1)))).le) _ hp
    intro k
    exact one_div_le_one_div_of_le (by positivity) (denominator_neg_lower hhi k)

theorem kernel_coefficients_summable {n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 11)
    (hgap : gap n ≠ 0) : Summable (fourierCoeff (twistedKernel n hgap)) := by
  apply (denominators_summable hlo hhi).of_norm_bounded
  intro k
  rw [twistedKernel_coefficient n hgap k (denominator_pos hlo hhi k).ne',
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr
      (denominator_pos hlo hhi k))]

/-- The genuine continuous Bloch extension of the printed elementary cell. -/
def green (n : ℕ) (hgap : gap n ≠ 0) (x : ℝ) : ℂ :=
  phase ((n : ℝ) * x) * twistedKernel n hgap (x : AddCircle heptagonP)

theorem green_continuous (n : ℕ) (hgap : gap n ≠ 0) : Continuous (green n hgap) := by
  exact (phase_continuous.comp (by fun_prop)).mul
    ((twistedKernel n hgap).continuous.comp (AddCircle.continuous_mk' _))

theorem green_eq_cell (n : ℕ) (hgap : gap n ≠ 0) {x : ℝ}
    (hx : x ∈ Icc 0 heptagonP) : green n hgap x = cell n x := by
  have hlift : twistedKernel n hgap (x : AddCircle heptagonP) = twistedCell n x := by
    by_cases hx0 : x = 0
    · subst x
      change liftIoc heptagonP 0 (twistedCell n) (0 : AddCircle heptagonP) = _
      rw [← AddCircle.coe_period heptagonP,
        liftIoc_coe_apply (show heptagonP ∈ Ioc 0 (0 + heptagonP) by
          exact ⟨by unfold heptagonP; positivity, by simp⟩)]
      exact (twistedCell_endpoints n hgap).symm
    · change liftIoc heptagonP 0 (twistedCell n) (x : AddCircle heptagonP) = _
      exact liftIoc_coe_apply ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), by simpa using hx.2⟩
  unfold green
  rw [hlift, twistedCell, ← mul_assoc, phase_mul_neg, one_mul]

/-- Equation (B7), including pointwise convergence everywhere. -/
theorem green_hasSum {n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 11)
    (hgap : gap n ≠ 0) (x : ℝ) :
    HasSum (fun k : ℤ => phase (frequency n k * x) / (denominator n k : ℂ))
      (green n hgap x) := by
  have h := has_pointwise_sum_fourier_series_of_summable
    (kernel_coefficients_summable hlo hhi hgap) (x : AddCircle heptagonP)
  have hm := h.mul_left (phase ((n : ℝ) * x))
  convert hm using 1
  · funext k
    rw [twistedKernel_coefficient n hgap k (denominator_pos hlo hhi k).ne',
      smul_eq_mul, cell_character]
    push_cast
    have he : phase (frequency n k * x) =
        phase ((n : ℝ) * x) * phase (14 * (k : ℝ) * x) := by
      rw [← ResidualTrig.phase_add]
      congr 1
      unfold frequency
      ring
    rw [he]
    ring
  · rfl

theorem green_add_int_period (n : ℕ) (hgap : gap n ≠ 0) (x : ℝ) (j : ℤ) :
    green n hgap (x + (j : ℝ) * heptagonP) =
      phase ((n : ℝ) * (j : ℝ) * heptagonP) * green n hgap x := by
  have hp : Function.Periodic
      (fun y : ℝ => twistedKernel n hgap (y : AddCircle heptagonP)) heptagonP := by
    intro y
    change twistedKernel n hgap ((y + heptagonP : ℝ) : AddCircle heptagonP) =
      twistedKernel n hgap (y : AddCircle heptagonP)
    rw [AddCircle.coe_add_period]
  have hx := hp.int_mul j x
  change twistedKernel n hgap ((x + (j : ℝ) * heptagonP : ℝ) : AddCircle heptagonP) =
    twistedKernel n hgap (x : AddCircle heptagonP) at hx
  unfold green
  rw [hx,
    show (n : ℝ) * (x + (j : ℝ) * heptagonP) =
      (n : ℝ) * (j : ℝ) * heptagonP + (n : ℝ) * x by ring,
    ResidualTrig.phase_add]
  ring

theorem green_neg {n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 11)
    (hgap : gap n ≠ 0) (x : ℝ) : green n hgap (-x) = star (green n hgap x) := by
  rw [← (green_hasSum hlo hhi hgap (-x)).tsum_eq,
    ← (green_hasSum hlo hhi hgap x).tsum_eq, tsum_star]
  apply tsum_congr
  intro k
  simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.star_def, ← phase_neg]
  congr 2
  ring

theorem cell_add (n : ℕ) (x y : ℝ) :
    cell n (x + y) = cell n x * (Real.cos y : ℂ) +
      cellDerivative n x * (Real.sin y : ℂ) := by
  simp only [cell, cellDerivative, Real.cos_add, Real.sin_add]
  push_cast
  ring

theorem cell_sub (n : ℕ) (x y : ℝ) :
    cell n (x - y) = cell n x * (Real.cos y : ℂ) -
      cellDerivative n x * (Real.sin y : ℂ) := by
  rw [sub_eq_add_neg, cell_add, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem cell_add_period (n : ℕ) (hgap : gap n ≠ 0) (x : ℝ) :
    cell n (x + heptagonP) =
      phase ((n : ℝ) * heptagonP) *
        (cell n x + (heptagonP : ℂ) * (Real.sin x : ℂ)) := by
  rw [add_comm x heptagonP, cell_add, cell_endpoint n hgap,
    cellDerivative_endpoint n hgap]
  unfold cell
  ring

/-- The actual derivative jump, expressed as a sine correction to the
analytic cell continuation on the preceding half-cell. -/
theorem green_near_zero (n : ℕ) (hgap : gap n ≠ 0) {x : ℝ}
    (hx : x ∈ Icc (-heptagonP) heptagonP) :
    green n hgap x = cell n x +
      if x < 0 then (heptagonP : ℂ) * (Real.sin x : ℂ) else 0 := by
  by_cases hx0 : x < 0
  · rw [if_pos hx0]
    have hxp : x + heptagonP ∈ Icc 0 heptagonP := ⟨by linarith [hx.1], by linarith⟩
    have h := green_add_int_period n hgap (x + heptagonP) (-1)
    norm_num only [Int.cast_neg, Int.cast_one, mul_neg_one, neg_one_mul] at h
    rw [show x + heptagonP + -heptagonP = x by ring,
      green_eq_cell n hgap hxp, cell_add_period n hgap] at h
    rw [h, ← mul_assoc]
    simpa only [neg_mul, phase_neg_mul, one_mul]
  · rw [if_neg hx0, add_zero]
    exact green_eq_cell n hgap ⟨le_of_not_gt hx0, hx.2⟩

/-- The analogous correction across the right endpoint of a Bloch cell. -/
theorem green_near_period (n : ℕ) (hgap : gap n ≠ 0) {x : ℝ}
    (hx : x ∈ Icc 0 (2 * heptagonP)) :
    green n hgap x = cell n x -
      if heptagonP < x then (heptagonP : ℂ) * phase ((n : ℝ) * heptagonP) *
        (Real.sin (x - heptagonP) : ℂ) else 0 := by
  by_cases hpx : heptagonP < x
  · rw [if_pos hpx]
    have hxp : x - heptagonP ∈ Icc 0 heptagonP := ⟨by linarith, by linarith [hx.2]⟩
    have h := green_add_int_period n hgap (x - heptagonP) 1
    norm_num only [Int.cast_one, mul_one, one_mul] at h
    rw [sub_add_cancel, green_eq_cell n hgap hxp] at h
    have hc := cell_add_period n hgap (x - heptagonP)
    rw [sub_add_cancel] at hc
    rw [h, hc]
    ring
  · rw [if_neg hpx, sub_zero]
    exact green_eq_cell n hgap ⟨hx.1, le_of_not_gt hpx⟩

def projectedTriangle (n : ℕ) (hgap : gap n ≠ 0) (t α θ : ℝ) : ℂ :=
  -green n hgap (t + α - θ) +
    (Real.cos α : ℂ) * green n hgap (t - θ) +
    (Real.sin α : ℂ) * green n hgap (t + Real.pi / 2 - θ)

theorem projectedTriangle_shift (n : ℕ) (hgap : gap n ≠ 0)
    (t α θ : ℝ) (j : ℤ) :
    projectedTriangle n hgap t α (θ + (j : ℝ) * heptagonP) =
      phase (-((n : ℝ) * (j : ℝ) * heptagonP)) * projectedTriangle n hgap t α θ := by
  have he (a : ℝ) : a - (θ + (j : ℝ) * heptagonP) =
      (a - θ) + ((-j : ℤ) : ℝ) * heptagonP := by push_cast; ring
  unfold projectedTriangle
  rw [he, he, he, green_add_int_period n hgap _ (-j), green_add_int_period n hgap _ (-j),
    green_add_int_period n hgap _ (-j)]
  simp only [Int.cast_neg]
  rw [show (n : ℝ) * -(j : ℝ) * heptagonP = -((n : ℝ) * (j : ℝ) * heptagonP) by ring]
  ring

/-- Exact reflection (B8), valid before the aspect is specialized to its
root.  The coefficients are swapped because the acute angles complement
each other. -/
theorem projectedTriangle_reflection {n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 11)
    (hgap : gap n ≠ 0) (t α u : ℝ) :
    projectedTriangle n hgap (heptagonL - t) (Real.pi / 2 - α) (heptagonL + u) =
      phase ((n : ℝ) * 3 * heptagonP) *
        star (projectedTriangle n hgap t α (heptagonL - u)) := by
  have h₁ : heptagonL - t + (Real.pi / 2 - α) - (heptagonL + u) =
      -(t + α - (heptagonL - u)) + (3 : ℤ) * heptagonP := by
    norm_num
    unfold heptagonL heptagonP
    ring
  have h₂ : heptagonL - t - (heptagonL + u) =
      -(t + Real.pi / 2 - (heptagonL - u)) + (3 : ℤ) * heptagonP := by
    norm_num
    unfold heptagonL heptagonP
    ring
  have h₃ : heptagonL - t + Real.pi / 2 - (heptagonL + u) =
      -(t - (heptagonL - u)) + (3 : ℤ) * heptagonP := by
    norm_num
    unfold heptagonL heptagonP
    ring
  unfold projectedTriangle
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, h₁, h₂, h₃]
  rw [green_add_int_period n hgap _ 3, green_add_int_period n hgap _ 3,
    green_add_int_period n hgap _ 3]
  simp only [green_neg hlo hhi hgap,
    Int.cast_ofNat, star_add, star_neg, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-! ## Termwise integration against arbitrary integrable densities -/

def weightedTerm (n : ℕ) (w : ℝ → ℝ) (t : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  (w x : ℂ) * phase (frequency n k * (t - x)) / (denominator n k : ℂ)

theorem weightedTerm_integrable {n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 11)
    {μ : Measure ℝ} {w : ℝ → ℝ} (hw : Integrable w μ) (t : ℝ) (k : ℤ) :
    Integrable (weightedTerm n w t k) μ := by
  have hphase : AEStronglyMeasurable
      (fun x : ℝ => phase (frequency n k * (t - x))) μ :=
    (phase_continuous.comp (by fun_prop)).aestronglyMeasurable
  exact ((hw.ofReal : Integrable (fun x => (w x : ℂ)) μ).mul_bdd hphase
    (Filter.Eventually.of_forall fun x => (ResidualRecovery.phase_norm _).le)).div_const _

theorem weightedTerm_norm_integral {n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 11)
    (μ : Measure ℝ) (w : ℝ → ℝ) (t : ℝ) (k : ℤ) :
    (∫ x, ‖weightedTerm n w t k x‖ ∂μ) =
      (∫ x, |w x| ∂μ) / denominator n k := by
  simp only [weightedTerm, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, ResidualRecovery.phase_norm, mul_one,
    abs_of_pos (denominator_pos hlo hhi k), div_eq_mul_inv, norm_inv,
    integral_mul_const]

/-- All exchanges of the infinite alias series and the curvature integral
are justified by an explicit summable integral of norms. -/
theorem integral_green_hasSum {n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 11)
    (hgap : gap n ≠ 0) {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw : Integrable w μ) (t : ℝ) :
    HasSum (fun k : ℤ => ∫ x, weightedTerm n w t k x ∂μ)
      (∫ x, (w x : ℂ) * green n hgap (t - x) ∂μ) := by
  have hnorm : Summable (fun k : ℤ => ∫ x, ‖weightedTerm n w t k x‖ ∂μ) := by
    simp_rw [weightedTerm_norm_integral hlo hhi]
    simpa only [div_eq_mul_inv, one_mul] using
      (denominators_summable hlo hhi).mul_left (∫ x, |w x| ∂μ)
  have h := hasSum_integral_of_summable_integral_norm
    (weightedTerm_integrable hlo hhi hw t) hnorm
  have hpoint (x : ℝ) : (∑' k : ℤ, weightedTerm n w t k x) =
      (w x : ℂ) * green n hgap (t - x) := by
    have hs := (green_hasSum hlo hhi hgap (t - x)).mul_left (w x : ℂ)
    have hs' : HasSum (fun k : ℤ => weightedTerm n w t k x)
        ((w x : ℂ) * green n hgap (t - x)) := by
      convert hs using 1
      funext k
      unfold weightedTerm
      ring
    exact hs'.tsum_eq
  simpa only [hpoint] using h

theorem residual_frequency_range (h : Fin 4) :
    3 ≤ Certificate.residualHarmonic h ∧ Certificate.residualHarmonic h ≤ 11 := by
  fin_cases h <;> decide

/-- The four actual residual kernels have the series used in the manuscript,
with every denominator, endpoint and convergence condition discharged. -/
theorem actual_green_hasSum (h : Fin 4) (x : ℝ) :
    HasSum (fun k : ℤ =>
      phase (frequency (Certificate.residualHarmonic h) k * x) /
        (denominator (Certificate.residualHarmonic h) k : ℂ))
      (green (Certificate.residualHarmonic h) (residual_gap_pos h).ne' x) :=
  green_hasSum (residual_frequency_range h).1 (residual_frequency_range h).2
    (residual_gap_pos h).ne' x

end Linderholm.BlochGreen
