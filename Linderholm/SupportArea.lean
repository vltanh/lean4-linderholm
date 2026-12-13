/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.BodyGraphs
public import Linderholm.CurvatureFourier

/-!
# Actual Lebesgue area in support coordinates

Cavalieri's formula for the actual upper and lower graphs, followed by
absolutely continuous substitution, proves the area formula without appealing
to an unformalized Green theorem. Flat parts of the normal parametrization
are allowed throughout.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Linderholm
namespace BodyGraphs

open SupportTriangles

private theorem x_eq_boundaryCoordinate (K : ConvexBody) :
    x K = boundaryCoordinate K (normal 0) := by
  funext t
  simp [x, boundaryCoordinate, normal_inner]

private theorem y_eq_boundaryCoordinate (K : ConvexBody) :
    y K = boundaryCoordinate K (tangent 0) := by
  funext t
  simp [y, boundaryCoordinate, tangent_eq_normal, normal_inner]

theorem x_lipschitz (K : ConvexBody) {w : ℝ} (hw : HasConstantWidth K.carrier w) :
    LipschitzWith (Real.toNNReal w) (x K) := by
  rw [x_eq_boundaryCoordinate]
  simpa only [normal_norm, mul_one] using boundaryCoordinate_lipschitz K hw (normal 0)

theorem y_lipschitz (K : ConvexBody) {w : ℝ} (hw : HasConstantWidth K.carrier w) :
    LipschitzWith (Real.toNNReal w) (y K) := by
  rw [y_eq_boundaryCoordinate]
  simpa only [tangent_norm, mul_one] using boundaryCoordinate_lipschitz K hw (tangent 0)

theorem x_absolutelyContinuous (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (x K) a b :=
  (x_lipschitz K hw).lipschitzOnWith.absolutelyContinuousOnInterval

theorem y_absolutelyContinuous (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (y K) a b :=
  (y_lipschitz K hw).lipschitzOnWith.absolutelyContinuousOnInterval

theorem x_hasDerivAt (K : ConvexBody) {w : ℝ} (hw : HasConstantWidth K.carrier w)
    {t : ℝ} (ht : DifferentiableAt ℝ (angularSupportPoint K) t) :
    HasDerivAt (x K) (-(curvatureDensity K t * Real.sin t)) t := by
  rw [x_eq_boundaryCoordinate]
  simpa [tangent, normal, PiLp.inner_apply,
    Fin.sum_univ_two] using boundaryCoordinate_hasDerivAt K hw (normal 0) ht

theorem y_hasDerivAt (K : ConvexBody) {w : ℝ} (hw : HasConstantWidth K.carrier w)
    {t : ℝ} (ht : DifferentiableAt ℝ (angularSupportPoint K) t) :
    HasDerivAt (y K) (curvatureDensity K t * Real.cos t) t := by
  rw [y_eq_boundaryCoordinate]
  simpa [tangent, PiLp.inner_apply,
    Fin.sum_univ_two] using boundaryCoordinate_hasDerivAt K hw (tangent 0) ht

theorem y_period_end (K : ConvexBody) : y K (2 * Real.pi) = y K 0 := by
  have h := angularSupportPoint_periodic K 0
  simpa only [y, zero_add] using congrArg (fun p : Plane => p 1) h

theorem y_dx_intervalIntegrable (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (a b : ℝ) :
    IntervalIntegrable (fun t => y K t * deriv (x K) t) volume a b :=
  (x_absolutelyContinuous K hw a b).intervalIntegrable_deriv.continuousOn_mul
    (y_continuous K hw).continuousOn

theorem x_dy_intervalIntegrable (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (a b : ℝ) :
    IntervalIntegrable (fun t => x K t * deriv (y K) t) volume a b :=
  (y_absolutelyContinuous K hw a b).intervalIntegrable_deriv.continuousOn_mul
    (x_continuous K hw).continuousOn

theorem upper_boundary_substitution (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    (∫ t in (0 : ℝ)..Real.pi, y K t * deriv (x K) t) =
      -(∫ a in left K..right K, upper K a) := by
  calc
    (∫ t in (0 : ℝ)..Real.pi, y K t * deriv (x K) t) =
        ∫ t in (0 : ℝ)..Real.pi, upper K (x K t) * deriv (x K) t := by
      apply intervalIntegral.integral_congr
      intro t ht
      change y K t * deriv (x K) t = upper K (x K t) * deriv (x K) t
      rw [upper_at K hw (by simpa only [uIcc_of_le Real.pi_pos.le] using ht)]
    _ = ∫ a in x K 0..x K Real.pi, upper K a :=
      VerticalArea.integral_comp_mul_deriv_on (x_lipschitz K hw)
        (left_le_right K) (upper_continuousOn K hw) (fun t _ => x_mem_projection K t)
    _ = _ := intervalIntegral.integral_symm (left K) (right K)

theorem lower_boundary_substitution (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    (∫ t in Real.pi..2 * Real.pi, y K t * deriv (x K) t) =
      ∫ a in left K..right K, lower K a := by
  calc
    (∫ t in Real.pi..2 * Real.pi, y K t * deriv (x K) t) =
        ∫ t in Real.pi..2 * Real.pi, lower K (x K t) * deriv (x K) t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hlo : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
      change y K t * deriv (x K) t = lower K (x K t) * deriv (x K) t
      rw [lower_at K hw (by simpa only [uIcc_of_le hlo] using ht)]
    _ = ∫ a in x K Real.pi..x K (2 * Real.pi), lower K a :=
      VerticalArea.integral_comp_mul_deriv_on (x_lipschitz K hw)
        (left_le_right K) (lower_continuousOn K hw) (fun t _ => x_mem_projection K t)
    _ = _ := by rw [x_period_end]; rfl

/-- The oriented boundary integral is obtained from the actual graph area.
This is the needed planar Green formula, proved here from one-dimensional
substitution and the actual vertical fibres. -/
theorem area_eq_neg_integral_y_dx (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    K.area = -(∫ t in (0 : ℝ)..2 * Real.pi, y K t * deriv (x K) t) := by
  have hupper : IntervalIntegrable (upper K) volume (left K) (right K) := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (left_le_right K)] using upper_continuousOn K hw
  have hlower : IntervalIntegrable (lower K) volume (left K) (right K) := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (left_le_right K)] using lower_continuousOn K hw
  rw [area_eq_graph_integral K hw, intervalIntegral.integral_sub hupper hlower,
    ← intervalIntegral.integral_add_adjacent_intervals
      (y_dx_intervalIntegrable K hw 0 Real.pi)
      (y_dx_intervalIntegrable K hw Real.pi (2 * Real.pi)),
    upper_boundary_substitution K hw, lower_boundary_substitution K hw]
  ring

theorem support_curvature_eq_boundary_determinant_ae (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    ∀ᵐ t : ℝ, angularSupport K t * curvatureDensity K t =
      x K t * deriv (y K) t - y K t * deriv (x K) t := by
  filter_upwards [angularSupportPoint_ae_differentiable K hw] with t ht
  rw [(x_hasDerivAt K hw ht).deriv, (y_hasDerivAt K hw ht).deriv]
  have hsupport : angularSupport K t = x K t * Real.cos t + y K t * Real.sin t := by
    rw [← angularSupportPoint_inner K t, normal_inner]
    rfl
  rw [hsupport]
  ring

theorem integral_support_curvature_eq_neg_two_y_dx (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    (∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * curvatureDensity K t) =
      -2 * ∫ t in (0 : ℝ)..2 * Real.pi, y K t * deriv (x K) t := by
  have hibp := (x_absolutelyContinuous K hw 0 (2 * Real.pi)).integral_mul_deriv_eq_deriv_mul (y_absolutelyContinuous K hw 0 (2 * Real.pi))
  rw [x_period_end, y_period_end] at hibp
  change (∫ t in (0 : ℝ)..2 * Real.pi, x K t * deriv (y K) t) =
    x K 0 * y K 0 - x K 0 * y K 0 -
      ∫ t in (0 : ℝ)..2 * Real.pi, deriv (x K) t * y K t at hibp
  simp only [sub_self, zero_sub] at hibp
  have hcomm : (fun t : ℝ => deriv (x K) t * y K t) =
      fun t : ℝ => y K t * deriv (x K) t := by
    funext t
    ring
  rw [hcomm] at hibp
  calc
    (∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * curvatureDensity K t) =
        ∫ t in (0 : ℝ)..2 * Real.pi,
          (x K t * deriv (y K) t - y K t * deriv (x K) t) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [support_curvature_eq_boundary_determinant_ae K hw] with t ht _
      exact ht
    _ = (∫ t in (0 : ℝ)..2 * Real.pi, x K t * deriv (y K) t) -
        ∫ t in (0 : ℝ)..2 * Real.pi, y K t * deriv (x K) t :=
      intervalIntegral.integral_sub (x_dy_intervalIntegrable K hw 0 (2 * Real.pi))
        (y_dx_intervalIntegrable K hw 0 (2 * Real.pi))
    _ = _ := by rw [hibp]; ring

end BodyGraphs

/-- The actual two-dimensional Lebesgue area of every constant-width body.
No smoothness or finite Fourier support hypothesis is imposed. -/
theorem area_eq_half_integral_support_curvature (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    K.area = (1 / 2 : ℝ) *
      ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * curvatureDensity K t := by
  rw [BodyGraphs.area_eq_neg_integral_y_dx K hw,
    BodyGraphs.integral_support_curvature_eq_neg_two_y_dx K hw]
  ring

theorem area_eq_half_support_energy (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    K.area = (1 / 2 : ℝ) *
      ((∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t ^ 2) -
        ∫ t in (0 : ℝ)..2 * Real.pi, deriv (angularSupport K) t ^ 2) := by
  rw [area_eq_half_integral_support_curvature K hw, support_curvature_integral_energy K hw]

end Linderholm
