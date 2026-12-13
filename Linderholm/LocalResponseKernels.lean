module

public import Linderholm.LocalMassBounds

@[expose] public section

/-!
# Lipschitz response kernels and exact local switch multipliers

These are the actual third and fifth Bloch projections of the two reflected
triangle families.  Their Lipschitz constants and switch-value lower bounds
are derived from the global Green kernels and the exact rational enclosures
of the unique aspect root.
-/

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Linderholm.LocalResponse

open Set MeasureTheory
open scoped BigOperators
open ResidualTrig (phase)
open BlochGreen BlochResidualIdentification ResidualCoefficients
open IntervalCertificate Certificate RealFourier SevenPointConvolution

def residualIndex (j : Fin 2) : Fin 4 := ⟨j.val, by omega⟩
def greenIndex (j : Fin 2) : Fin 3 := ⟨j.val, by omega⟩
def responseLip (j : Fin 2) : ℚ := (121 / 50) * SwitchPotential.derivativeBound (greenIndex j)
def switchLower : Fin 2 → ℚ := ![1 / 4, 3 / 40]

theorem mode_eq (j : Fin 2) : residualHarmonic (residualIndex j) =
    SwitchPotential.mode (greenIndex j) := by fin_cases j <;> rfl

theorem cosine_sine_abs_sum (α : ℝ) : |Real.cos α| + |Real.sin α| ≤ (71 / 50 : ℝ) := by
  have hc := abs_nonneg (Real.cos α)
  have hs := abs_nonneg (Real.sin α)
  have he := Real.cos_sq_add_sin_sq α
  have hd := sq_nonneg (|Real.cos α| - |Real.sin α|)
  nlinarith [sq_abs (Real.cos α), sq_abs (Real.sin α)]

theorem projected_difference_le (j : Fin 2) (t α x y : ℝ) :
    ‖projectedTriangle (residualHarmonic (residualIndex j))
        (residual_gap_pos (residualIndex j)).ne' t α x -
      projectedTriangle (residualHarmonic (residualIndex j))
        (residual_gap_pos (residualIndex j)).ne' t α y‖ ≤
      (responseLip j : ℝ) * |x - y| := by
  let g := green (residualHarmonic (residualIndex j))
    (residual_gap_pos (residualIndex j)).ne'
  let C : ℝ := SwitchPotential.derivativeBound (greenIndex j)
  have hC : 0 ≤ C := by fin_cases j <;> norm_num [C, greenIndex, SwitchPotential.derivativeBound]
  have hg (a : ℝ) : ‖g (a - x) - g (a - y)‖ ≤ C * |x - y| := by
    have h := (lipschitzWith_iff_norm_sub_le.mp (SwitchPotential.green_lipschitz (greenIndex j)))
      (a - x) (a - y)
    rw [Real.toNNReal_of_nonneg hC, Real.norm_eq_abs,
      show a - x - (a - y) = -(x - y) by ring, abs_neg] at h
    simpa only [g, mode_eq, NNReal.coe_mk] using h
  have he : projectedTriangle (residualHarmonic (residualIndex j))
      (residual_gap_pos (residualIndex j)).ne' t α x -
      projectedTriangle (residualHarmonic (residualIndex j))
      (residual_gap_pos (residualIndex j)).ne' t α y =
      -(g (t + α - x) - g (t + α - y)) +
      (Real.cos α : ℂ) * (g (t - x) - g (t - y)) +
      (Real.sin α : ℂ) * (g (t + Real.pi / 2 - x) - g (t + Real.pi / 2 - y)) := by
    unfold projectedTriangle g
    ring
  rw [he]
  calc
    _ ≤ ‖g (t + α - x) - g (t + α - y)‖ +
        |Real.cos α| * ‖g (t - x) - g (t - y)‖ +
        |Real.sin α| * ‖g (t + Real.pi / 2 - x) - g (t + Real.pi / 2 - y)‖ := by
      have h₁ := norm_add_le
        (-(g (t + α - x) - g (t + α - y)) +
          (Real.cos α : ℂ) * (g (t - x) - g (t - y)))
        ((Real.sin α : ℂ) * (g (t + Real.pi / 2 - x) - g (t + Real.pi / 2 - y)))
      have h₂ := norm_add_le (-(g (t + α - x) - g (t + α - y)))
        ((Real.cos α : ℂ) * (g (t - x) - g (t - y)))
      simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h₁ h₂
      linarith
    _ ≤ (1 + |Real.cos α| + |Real.sin α|) * (C * |x - y|) := by
      have hc := mul_le_mul_of_nonneg_left (hg t) (abs_nonneg (Real.cos α))
      have hs := mul_le_mul_of_nonneg_left (hg (t + Real.pi / 2)) (abs_nonneg (Real.sin α))
      nlinarith [hg (t + α)]
    _ ≤ (121 / 50 : ℝ) * (C * |x - y|) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC (abs_nonneg _))
      linarith [cosine_sine_abs_sum α]
    _ = _ := by simp only [responseLip, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]; ring

theorem plus_difference_le (z : ℝ) (j : Fin 2) (x y : ℝ) :
    ‖actualProjected z (residualIndex j) x - actualProjected z (residualIndex j) y‖ ≤
      (responseLip j : ℝ) * |x - y| := projected_difference_le j _ _ _ _

theorem minus_difference_le (z : ℝ) (j : Fin 2) (x y : ℝ) :
    ‖actualReflectedProjected z (residualIndex j) x - actualReflectedProjected z (residualIndex j) y‖ ≤
      (responseLip j : ℝ) * |x - y| := projected_difference_le j _ _ _ _

theorem switch_lower_checks : ∀ j : Fin 2,
    switchLower j ^ 2 ≤ (Expr.bounds inputBoxes
      (denominatorNormExpr (residualHarmonic (residualIndex j)))).lower := by decide +kernel

theorem actual_switch_lower {z : ℝ} (hz : RootSpecification z) (j : Fin 2) :
    (switchLower j : ℝ) ≤ ‖actualProjected z (residualIndex j) heptagonL‖ := by
  have h := Expr.bounds_sound inputBoxes (inputValues z) (input_values_contained hz)
    (denominatorNormExpr (residualHarmonic (residualIndex j)))
    (denominator_and_spread_checks (residualIndex j)).1
  rw [denominatorNormExpr_value, ← actualProjected_center hz] at h
  have hb : (switchLower j : ℝ) ^ 2 ≤
      (Expr.bounds inputBoxes (denominatorNormExpr (residualHarmonic (residualIndex j)))).lower := by
    exact_mod_cast switch_lower_checks j
  have hn := norm_nonneg (actualProjected z (residualIndex j) heptagonL)
  have hc : 0 ≤ (switchLower j : ℝ) := by fin_cases j <;> norm_num [switchLower]
  nlinarith [h.1]

theorem projected_full_periodic (h : Fin 4) (t α : ℝ) :
    Function.Periodic (projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne' t α)
      (2 * Real.pi) := by
  intro θ
  have hs := projectedTriangle_shift (residualHarmonic h) (residual_gap_pos h).ne' t α θ 14
  have hp : (14 : ℤ) * heptagonP = 2 * Real.pi := by norm_num; unfold heptagonP; ring
  have he : -((residualHarmonic h : ℝ) * (14 : ℤ) * heptagonP) =
      ((-(residualHarmonic h : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    unfold heptagonP
    ring
  rw [hp, he, phase_int_period, one_mul] at hs
  exact hs

theorem reference_projected_integral_zero (h : Fin 4) (t α : ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (ActualRecovery.referenceStep θ : ℂ) *
      projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne' t α θ) = 0 := by
  let F := projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne' t α
  have hp : Function.Periodic (fun θ => (ActualRecovery.referenceStep θ : ℂ) * F θ)
      (2 * Real.pi) := by
    intro θ
    dsimp only [F]
    rw [ActualRecovery.referenceStep_full_periodic θ, projected_full_periodic h t α θ]
  have he (θ : ℝ) : (ActualRecovery.referenceStep (θ + 2 * heptagonP) : ℂ) *
      F (θ + 2 * heptagonP) = phase (-((residualHarmonic h : ℝ) * 2 * heptagonP)) *
        ((ActualRecovery.referenceStep θ : ℂ) * F θ) := by
    have hs := projectedTriangle_shift (residualHarmonic h) (residual_gap_pos h).ne' t α θ 2
    norm_num only [Int.cast_ofNat] at hs
    dsimp only [F]
    rw [ActualRecovery.referenceStep_periodic θ, hs]
    ring
  have hs := periodic_integral_shift hp (2 * heptagonP)
  simp_rw [he] at hs
  rw [intervalIntegral.integral_const_mul] at hs
  have hz : (phase (-((residualHarmonic h : ℝ) * 2 * heptagonP)) - 1) *
      (∫ θ in (0 : ℝ)..2 * Real.pi, (ActualRecovery.referenceStep θ : ℂ) * F θ) = 0 := by
    linear_combination hs
  exact (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (ActualRecovery.residual_short_phase_ne_one h))

theorem projected_deviation_integral (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (h : Fin 4) (t α : ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (ActualRecovery.deviation K θ : ℂ) *
      projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne' t α θ) =
    ∫ θ in (0 : ℝ)..2 * Real.pi, (centeredCurvature K 1 θ : ℂ) *
      projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne' t α θ := by
  have hc := projectedTriangle_continuous (residualHarmonic h) (residual_gap_pos h).ne' t α
  have hi : IntervalIntegrable (fun θ => (ActualRecovery.referenceStep θ : ℂ) *
      projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne' t α θ)
      volume 0 (2 * Real.pi) := by
    apply (complexBounded_intervalIntegrable (C := 1 / 2)
      (Complex.continuous_ofReal.measurable.comp ActualRecovery.referenceStep_measurable)
      (fun θ => by
        change ‖(ActualRecovery.referenceStep θ : ℂ)‖ ≤ 1 / 2
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
        (ActualRecovery.referenceStep_abs θ).le) _ _).mul_continuousOn hc.continuousOn
  simp only [ActualRecovery.deviation, Complex.ofReal_sub, sub_mul]
  rw [intervalIntegral.integral_sub (curvature_projected_intervalIntegrable K hw
    (residualHarmonic h) (residual_gap_pos h).ne' t α) hi,
    reference_projected_integral_zero, sub_zero]

theorem projected_atomic_sum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (h : Fin 4) (t α : ℝ) :
    (1 / Real.pi : ℂ) * (∑ j ∈ Finset.range 14, (SwitchPrimitive.mass K j : ℂ) *
      projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne' t α (SwitchPrimitive.switch j)) =
      (projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne' t α heptagonL *
        phase ((residualHarmonic h : ℝ) * heptagonL)) *
      SwitchMass.coefficient (SwitchMass.bodyMasses K) (residualHarmonic h : ℤ) := by
  let F := projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne' t α
  have he (j : ℕ) : F (SwitchPrimitive.switch j) =
      (F heptagonL * phase ((residualHarmonic h : ℝ) * heptagonL)) *
        phase (-((residualHarmonic h : ℝ) * SwitchPrimitive.switch j)) := by
    have hs := projectedTriangle_shift (residualHarmonic h) (residual_gap_pos h).ne'
      t α heptagonL (j : ℤ)
    change F (heptagonL + ((j : ℤ) : ℝ) * heptagonP) = _ at hs
    have harg : heptagonL + ((j : ℤ) : ℝ) * heptagonP = SwitchPrimitive.switch j := by
      unfold SwitchPrimitive.switch
      push_cast
      ring
    rw [harg] at hs
    rw [hs]
    calc
      _ = F heptagonL * phase (-((residualHarmonic h : ℝ) * (j : ℝ) * heptagonP)) := by
        push_cast
        ring
      _ = F heptagonL *
          (phase ((residualHarmonic h : ℝ) * heptagonL) *
            phase (-((residualHarmonic h : ℝ) * SwitchPrimitive.switch j))) := by
        rw [← ResidualTrig.phase_add]
        congr 2
        unfold SwitchPrimitive.switch
        ring
      _ = _ := by ring
  have hs : (∑ j ∈ Finset.range 14, (SwitchPrimitive.mass K j : ℂ) * F (SwitchPrimitive.switch j)) =
      (F heptagonL * phase ((residualHarmonic h : ℝ) * heptagonL)) *
        ∑ j ∈ Finset.range 14, (SwitchPrimitive.mass K j : ℂ) *
          phase (-((residualHarmonic h : ℝ) * SwitchPrimitive.switch j)) := by
    simp_rw [he]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hn : Odd (residualHarmonic h : ℤ) := by fin_cases h <;> norm_num [residualHarmonic]
  change (1 / Real.pi : ℂ) * (∑ j ∈ Finset.range 14,
      (SwitchPrimitive.mass K j : ℂ) * F (SwitchPrimitive.switch j)) = _
  have ha := SwitchPrimitive.switch_atoms_odd K hw (residualHarmonic h : ℤ) hn
  rw [Int.cast_natCast] at ha
  simp_rw [neg_mul] at ha
  rw [hs, ha]
  unfold SwitchMass.coefficient
  simp only [F, Int.cast_natCast, neg_mul]
  ring

end Linderholm.LocalResponse
