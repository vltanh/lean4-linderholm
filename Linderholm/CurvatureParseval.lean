/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CurvatureFourier

/-!
# Infinite Parseval identity for actual centered curvature

The body itself supplies the measurable bounded function used in Mathlib's
Fourier theorem. All integer frequencies occur in the HasSum statement;
there is no finite-support assumption. Coefficients in this module have the
standard complex normalization 1/(2*pi), whereas CurvatureFourier's real
sine and cosine coefficients use 1/pi.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Linderholm

def centeredCurvature (K : ConvexBody) (w t : ℝ) : ℝ := curvatureDensity K t - w / 2

theorem centeredCurvature_periodic (K : ConvexBody) (w : ℝ) :
    Function.Periodic (centeredCurvature K w) (2 * Real.pi) := by
  intro t
  simp only [centeredCurvature, curvatureDensity_periodic K t]

theorem centeredCurvature_measurable (K : ConvexBody) (w : ℝ) :
    Measurable (centeredCurvature K w) :=
  (curvatureDensity_measurable K).sub measurable_const

theorem centeredCurvature_abs_le (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    |centeredCurvature K w t| ≤ w / 2 := by
  obtain ⟨hl, hu⟩ := curvatureDensity_bounds K hw t
  apply abs_le.mpr
  unfold centeredCurvature
  constructor <;> linarith

theorem centeredCurvature_sq_le (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    centeredCurvature K w t ^ 2 ≤ w ^ 2 / 4 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (centeredCurvature_abs_le K hw t)
  have hp := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ centeredCurvature K w t + w / 2 by
    linarith)
  nlinarith

theorem centeredCurvature_memLp (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (p : ENNReal) (a b : ℝ) :
    MemLp (centeredCurvature K w) p (volume.restrict (Ioc a b)) := by
  apply MemLp.of_bound (centeredCurvature_measurable K w).aestronglyMeasurable (w / 2)
  exact Filter.Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs] using centeredCurvature_abs_le K hw t

theorem centeredCurvature_sq_intervalIntegrable (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (a b : ℝ) :
    IntervalIntegrable (fun t => centeredCurvature K w t ^ 2) volume a b := by
  apply IntervalIntegrable.mono_fun' (g := fun _ => w ^ 2 / 4) (by simp)
    ((centeredCurvature_measurable K w).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    change ‖centeredCurvature K w t ^ 2‖ ≤ w ^ 2 / 4
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact centeredCurvature_sq_le K hw t

def complexCenteredCurvature (K : ConvexBody) (w t : ℝ) : ℂ :=
  (centeredCurvature K w t : ℂ)

theorem complexCenteredCurvature_measurable (K : ConvexBody) (w : ℝ) :
    Measurable (complexCenteredCurvature K w) :=
  Complex.continuous_ofReal.measurable.comp (centeredCurvature_measurable K w)

theorem complexCenteredCurvature_memLp (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (p : ENNReal) (a b : ℝ) :
    MemLp (complexCenteredCurvature K w) p (volume.restrict (Ioc a b)) := by
  apply MemLp.of_bound (complexCenteredCurvature_measurable K w).aestronglyMeasurable (w / 2)
  exact Filter.Eventually.of_forall fun t => by
    simpa only [complexCenteredCurvature, Complex.norm_real, Real.norm_eq_abs] using
      centeredCurvature_abs_le K hw t

/-- Actual curvature coefficients with the complex normalization 1/(2*pi). -/
def curvatureComplexCoefficient (K : ConvexBody) (w : ℝ) (n : ℤ) : ℂ :=
  fourierCoeffOn (show (0 : ℝ) < 2 * Real.pi by positivity)
    (complexCenteredCurvature K w) n

/-- Full infinite Parseval, instantiated with the actual body's curvature. -/
theorem curvature_parseval (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    HasSum (fun n : ℤ => ‖curvatureComplexCoefficient K w n‖ ^ 2)
      ((2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..2 * Real.pi, centeredCurvature K w t ^ 2) := by
  have h := hasSum_sq_fourierCoeffOn
    (show (0 : ℝ) < 2 * Real.pi by positivity)
    (complexCenteredCurvature_memLp K hw 2 0 (2 * Real.pi))
  simpa only [curvatureComplexCoefficient, complexCenteredCurvature,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero, smul_eq_mul] using h

theorem curvature_coefficient_squares_summable (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    Summable (fun n : ℤ => ‖curvatureComplexCoefficient K w n‖ ^ 2) :=
  (curvature_parseval K hw).summable

/-- The full infinite curvature energy bound, in complex normalization. -/
theorem curvature_complex_energy_le (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    ∑' n : ℤ, ‖curvatureComplexCoefficient K w n‖ ^ 2 ≤ w ^ 2 / 4 := by
  rw [(curvature_parseval K hw).tsum_eq]
  have hi := intervalIntegral.integral_mono
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    (centeredCurvature_sq_intervalIntegrable K hw 0 (2 * Real.pi))
    (show IntervalIntegrable (fun _ : ℝ => w ^ 2 / 4) volume 0 (2 * Real.pi) by simp)
    (centeredCurvature_sq_le K hw)
  have hbound := mul_le_mul_of_nonneg_left hi
    (inv_nonneg.mpr (show (0 : ℝ) ≤ 2 * Real.pi by positivity))
  have hvalue : (2 * Real.pi)⁻¹ * (∫ _ in (0 : ℝ)..2 * Real.pi, w ^ 2 / 4) =
      w ^ 2 / 4 := by
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    field_simp [ne_of_gt Real.pi_pos]
  exact hbound.trans_eq hvalue

/-- Every finite projection is controlled by the same true infinite energy.
This is the justified bridge used for finite-frequency relaxations. -/
theorem curvature_finite_energy_le (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (s : Finset ℤ) :
    ∑ n ∈ s, ‖curvatureComplexCoefficient K w n‖ ^ 2 ≤ w ^ 2 / 4 := by
  exact (Summable.sum_le_tsum s (fun n _ => sq_nonneg _) (curvature_coefficient_squares_summable K hw)).trans
    (curvature_complex_energy_le K hw)

end Linderholm
