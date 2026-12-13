/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SwitchMomentFold
public import Linderholm.SwitchMassFourier

/-!
# Exact switch quadrature with a Lipschitz error bound

Each actual cell mass is moved to its own switch. The transportation cost
is exactly the full switch moment, without a regularity assumption on the
curvature density. The test function may be complex valued.

-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Linderholm.SwitchQuadrature

open SwitchPrimitive RealFourier

def distanceDensity (K : ConvexBody) (j : ℕ) (t : ℝ) : ℝ :=
  density K t * |t - switch j|

def atomSum (K : ConvexBody) (F : ℝ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range 14, (mass K j : ℂ) * F (switch j)

def error (K : ConvexBody) (F : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..2 * Real.pi, (ActualRecovery.deviation K t : ℂ) * F t) - atomSum K F

theorem distanceDensity_integrable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (j : ℕ) (a b : ℝ) : IntervalIntegrable (distanceDensity K j) volume a b :=
  ((density_isDensity K hw).intervalIntegrable a b).mul_continuousOn (by fun_prop)

theorem cellMoment_integral (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (j : ℕ) :
    cellMoment K j = ∫ t in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
      distanceDensity K j t := by
  have hl : (∫ u in (0 : ℝ)..heptagonL, (heptagonL - u) * leftDensity K j u) =
      ∫ u in (0 : ℝ)..heptagonL, distanceDensity K j ((j : ℝ) * heptagonP + u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le heptagonL_pos.le] at hu
    have he : ((j : ℝ) * heptagonP + u) - switch j = u - heptagonL := by
      unfold switch
      ring
    dsimp only
    rw [distanceDensity, he, abs_of_nonpos (by linarith [hu.2]), leftDensity_value]
    ring
  have hr : (∫ u in (0 : ℝ)..heptagonL, (heptagonL - u) * rightDensity K j u) =
      ∫ u in (0 : ℝ)..heptagonL, distanceDensity K j (((j + 1 : ℕ) : ℝ) * heptagonP - u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le heptagonL_pos.le] at hu
    have he : (((j + 1 : ℕ) : ℝ) * heptagonP - u) - switch j = heptagonL - u := by
      unfold switch heptagonL heptagonP
      push_cast
      ring
    dsimp only
    rw [distanceDensity, he, abs_of_nonneg (by linarith [hu.2]), rightDensity_value]
    ring
  rw [cellMoment_eq_distanceIntegral K hw]
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add
    (((leftDensity_isDensity K hw j).intervalIntegrable _ _).continuousOn_mul (by fun_prop))
    (((rightDensity_isDensity K hw j).intervalIntegrable _ _).continuousOn_mul (by fun_prop)),
    hl, hr, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left, add_zero, sub_zero]
  have hmid : ((j + 1 : ℕ) : ℝ) * heptagonP - heptagonL =
      (j : ℝ) * heptagonP + heptagonL := by
    unfold heptagonP heptagonL
    push_cast
    ring
  rw [hmid]
  exact intervalIntegral.integral_add_adjacent_intervals
    (distanceDensity_integrable K hw j _ _) (distanceDensity_integrable K hw j _ _)

theorem deviation_integrable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (a b : ℝ) : IntervalIntegrable (fun t => (ActualRecovery.deviation K t : ℂ)) volume a b := by
  apply complexBounded_intervalIntegrable (C := 1)
    (Complex.continuous_ofReal.measurable.comp (ActualRecovery.deviation_measurable K))
  intro t
  change ‖(ActualRecovery.deviation K t : ℂ)‖ ≤ 1
  simpa only [Complex.norm_real, Real.norm_eq_abs] using ActualRecovery.deviation_abs_le K hw t

theorem tested_deviation_integrable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {F : ℝ → ℂ} (hF : Continuous F) (a b : ℝ) :
    IntervalIntegrable (fun t => (ActualRecovery.deviation K t : ℂ) * F t) volume a b :=
  (deviation_integrable K hw a b).mul_continuousOn hF.continuousOn

theorem cell_error (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {F : ℝ → ℂ} (hF : Continuous F) (j : ℕ) :
    (∫ t in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
      (ActualRecovery.deviation K t : ℂ) * F t) - (mass K j : ℂ) * F (switch j) =
    ∫ t in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
      (ActualRecovery.deviation K t : ℂ) * (F t - F (switch j)) := by
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (tested_deviation_integrable K hw hF _ _)
    ((deviation_integrable K hw _ _).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  rfl

theorem cell_error_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {F : ℝ → ℂ} {C : NNReal} (hF : LipschitzWith C F) (j : ℕ) :
    ‖∫ t in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
      (ActualRecovery.deviation K t : ℂ) * (F t - F (switch j))‖ ≤ (C : ℝ) * cellMoment K j := by
  have hab : (j : ℝ) * heptagonP ≤ ((j + 1 : ℕ) : ℝ) * heptagonP := by
    push_cast
    have hp : 0 < heptagonP := by unfold heptagonP; positivity
    nlinarith
  have hbound : ∀ t, ‖(ActualRecovery.deviation K t : ℂ) * (F t - F (switch j))‖ ≤
      (C : ℝ) * distanceDensity K j t := by
    intro t
    have hf := hF.dist_le_mul t (switch j)
    rw [dist_eq_norm, Real.dist_eq] at hf
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left hf (abs_nonneg (ActualRecovery.deviation K t))
    unfold distanceDensity density
    nlinarith only [h]
  have h := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall (fun t _ => hbound t))
    ((distanceDensity_integrable K hw j _ _).const_mul (C : ℝ))
  rw [intervalIntegral.integral_const_mul, ← cellMoment_integral K hw j] at h
  exact h

theorem error_eq_cell_sum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {F : ℝ → ℂ} (hF : Continuous F) :
    error K F = ∑ j ∈ Finset.range 14,
      ∫ t in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
        (ActualRecovery.deviation K t : ℂ) * (F t - F (switch j)) := by
  simp_rw [← cell_error K hw hF]
  rw [Finset.sum_sub_distrib, intervalIntegral.sum_integral_adjacent_intervals]
  · simp only [Nat.cast_zero, Nat.cast_ofNat, zero_mul]
    rw [show (14 : ℝ) * heptagonP = 2 * Real.pi by unfold heptagonP; ring]
    rfl
  · intro j hj
    exact tested_deviation_integrable K hw hF _ _

/-- A complete actual-body switch quadrature estimate, for arbitrary
complex Lipschitz test functions. -/
theorem error_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {F : ℝ → ℂ} {C : NNReal} (hF : LipschitzWith C F) :
    ‖error K F‖ ≤ (C : ℝ) * localMoment K := by
  rw [error_eq_cell_sum K hw hF.continuous]
  calc
    ‖∑ j ∈ Finset.range 14, ∫ t in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
        (ActualRecovery.deviation K t : ℂ) * (F t - F (switch j))‖ ≤
        ∑ j ∈ Finset.range 14, ‖∫ t in (j : ℝ) * heptagonP..((j + 1 : ℕ) : ℝ) * heptagonP,
          (ActualRecovery.deviation K t : ℂ) * (F t - F (switch j))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range 14, (C : ℝ) * cellMoment K j :=
      Finset.sum_le_sum (fun j _ => cell_error_bound K hw hF j)
    _ = (C : ℝ) * localMoment K := by rw [← Finset.mul_sum]; rfl

theorem real_error_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x y, |F x - F y| ≤ C * |x - y|) :
    |(∫ t in (0 : ℝ)..2 * Real.pi, ActualRecovery.deviation K t * F t) -
      ∑ j ∈ Finset.range 14, mass K j * F (switch j)| ≤ C * localMoment K := by
  let c : NNReal := ⟨C, hC⟩
  have hf : LipschitzWith c F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (F x) (F y) ≤ C * dist x y
    simpa only [Real.dist_eq] using hF x y
  have hfc : LipschitzWith c (fun t => (F t : ℂ)) := by
    change LipschitzWith c (Complex.ofReal ∘ F)
    simpa only [one_mul] using Complex.isometry_ofReal.lipschitzWith.comp hf
  have h := error_bound K hw hfc
  have he : error K (fun t => (F t : ℂ)) =
      (((∫ t in (0 : ℝ)..2 * Real.pi, ActualRecovery.deviation K t * F t) -
        ∑ j ∈ Finset.range 14, mass K j * F (switch j) : ℝ) : ℂ) := by
    unfold error atomSum
    simp_rw [← Complex.ofReal_mul]
    rw [intervalIntegral.integral_ofReal]
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end Linderholm.SwitchQuadrature
