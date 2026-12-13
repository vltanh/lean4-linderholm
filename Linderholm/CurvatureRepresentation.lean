/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.ConstantWidthRegularity
public import Linderholm.SupportContinuity

/-!
# Measurable curvature of an actual constant-width body

The curvature is extracted from the Lipschitz map of actual support points.
This module proves measurability, local integrability, the almost-everywhere
support ODE, and the vanishing first curvature harmonics. None of these facts
is an assumption about the body. The Euclidean area formula is a separate
statement and is not asserted here.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Linderholm

open SupportTriangles

theorem curvatureDensity_measurable (K : ConvexBody) : Measurable (curvatureDensity K) :=
  (measurable_deriv (angularSupportPoint K)).inner tangent_lipschitz.continuous.measurable

theorem curvatureDensity_intervalIntegrable (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (a b : ℝ) :
    IntervalIntegrable (curvatureDensity K) volume a b := by
  apply IntervalIntegrable.mono_fun' (g := fun _ => w) (by simp)
    (curvatureDensity_measurable K).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖curvatureDensity K t‖ ≤ w
  rw [Real.norm_eq_abs, abs_of_nonneg (curvatureDensity_bounds K hw t).1]
  exact (curvatureDensity_bounds K hw t).2

theorem angularSupportPoint_periodic (K : ConvexBody) :
    Function.Periodic (angularSupportPoint K) (2 * Real.pi) := by
  intro t
  simp only [angularSupportPoint, normal_two_pi]

/-- Periodicity of the derivative also holds at exceptional points because
both derivatives are defined as zero there. -/
theorem vector_deriv_periodic {f : ℝ → Plane} {P : ℝ}
    (hf : Function.Periodic f P) : Function.Periodic (deriv f) P := by
  intro t
  by_cases ht : DifferentiableAt ℝ f t
  · have hx : HasDerivAt f (deriv f t) ((t + P) - P) := by
      simpa only [add_sub_cancel_right] using ht.hasDerivAt
    have ht' : HasDerivAt (fun s : ℝ => s - P) 1 (t + P) :=
      (hasDerivAt_id (t + P)).sub_const P
    have hd := hx.scomp (t + P) ht'
    change HasDerivAt (fun s : ℝ => f (s - P)) (1 • deriv f t) (t + P) at hd
    have he : (fun s : ℝ => f (s - P)) = f := by
      funext s
      simpa only [sub_add_cancel] using (hf (s - P)).symm
    rw [he] at hd
    simpa only [one_smul] using hd.deriv
  · have ht' : ¬DifferentiableAt ℝ f (t + P) := by
      intro h
      have ht' : HasDerivAt (fun s : ℝ => s + P) 1 t :=
        (hasDerivAt_id t).add_const P
      have hd := h.hasDerivAt.scomp t ht'
      change HasDerivAt (fun s : ℝ => f (s + P)) (1 • deriv f (t + P)) t at hd
      have he : (fun s : ℝ => f (s + P)) = f := funext hf
      rw [he] at hd
      exact ht hd.differentiableAt
    rw [deriv_zero_of_not_differentiableAt ht', deriv_zero_of_not_differentiableAt ht]

theorem tangent_two_pi (t : ℝ) : tangent (t + 2 * Real.pi) = tangent t := by
  ext i
  fin_cases i <;> simp [tangent, Real.sin_add, Real.cos_add]

theorem curvatureDensity_periodic (K : ConvexBody) :
    Function.Periodic (curvatureDensity K) (2 * Real.pi) := by
  intro t
  unfold curvatureDensity
  rw [vector_deriv_periodic (angularSupportPoint_periodic K) t, tangent_two_pi]

theorem angularSupport_deriv_periodic (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    Function.Periodic (deriv (angularSupport K)) (2 * Real.pi) := by
  intro t
  rw [angularSupport_deriv K hw, angularSupport_deriv K hw,
    angularSupportPoint_periodic K t, tangent_two_pi]

theorem angularSupport_lipschitz (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    LipschitzWith (Real.toNNReal (w + ‖angularSupportPoint K 0‖)) (angularSupport K) := by
  have hR : ∀ x ∈ K.carrier, ‖x‖ ≤ w + ‖angularSupportPoint K 0‖ := by
    intro x hx
    calc
      ‖x‖ = ‖(x - angularSupportPoint K 0) + angularSupportPoint K 0‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖x - angularSupportPoint K 0‖ + ‖angularSupportPoint K 0‖ := norm_add_le _ _
      _ ≤ w + ‖angularSupportPoint K 0‖ := by
        exact add_le_add (diameter_le_width K hw hx (K.supportPoint_mem _)) le_rfl
  have h := (support_lipschitzWith K hR).comp normal_lipschitz
  rw [mul_one] at h
  exact h

theorem angularSupport_absolutelyContinuous (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (angularSupport K) a b :=
  (angularSupport_lipschitz K hw).lipschitzOnWith.absolutelyContinuousOnInterval

theorem angularSupport_deriv_absolutelyContinuous (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (deriv (angularSupport K)) a b :=
  (angularSupport_deriv_lipschitz K hw).lipschitzOnWith.absolutelyContinuousOnInterval

/-- A real coordinate of the actual support-point parametrization. -/
def boundaryCoordinate (K : ConvexBody) (e : Plane) (t : ℝ) : ℝ :=
  inner ℝ (angularSupportPoint K t) e

theorem boundaryCoordinate_lipschitz (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (e : Plane) :
    LipschitzWith (Real.toNNReal (w * ‖e‖)) (boundaryCoordinate K e) := by
  apply LipschitzWith.of_dist_le'
  intro s t
  rw [Real.dist_eq, Real.dist_eq]
  have hx : ‖angularSupportPoint K s - angularSupportPoint K t‖ ≤ w * |s - t| := by
    have h := (angularSupportPoint_lipschitz K hw).dist_le_mul s t
    change dist (angularSupportPoint K s) (angularSupportPoint K t) ≤ w * dist s t at h
    simpa only [dist_eq_norm, Real.norm_eq_abs] using h
  calc
    |boundaryCoordinate K e s - boundaryCoordinate K e t| =
        |inner ℝ (angularSupportPoint K s - angularSupportPoint K t) e| := by
      rw [inner_sub_left]
      rfl
    _ ≤ ‖angularSupportPoint K s - angularSupportPoint K t‖ * ‖e‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ w * |s - t| * ‖e‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg e)
    _ = (w * ‖e‖) * |s - t| := by ring

theorem boundaryCoordinate_hasDerivAt (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (e : Plane) {t : ℝ}
    (ht : DifferentiableAt ℝ (angularSupportPoint K) t) :
    HasDerivAt (boundaryCoordinate K e)
      (curvatureDensity K t * inner ℝ (tangent t) e) t := by
  have h := ht.hasDerivAt.inner ℝ (hasDerivAt_const t e)
  unfold boundaryCoordinate
  simpa only [inner_zero_right, zero_add,
    angularSupportPoint_deriv_eq K hw ht, real_inner_smul_left] using h

/-- Integration of the true curvature velocity reproduces the chord between
the actual endpoints. This is the fundamental theorem of calculus for the
Lipschitz boundary parametrization, applied to each scalar coordinate. -/
theorem integral_curvature_tangent_coordinate (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (e : Plane) (a b : ℝ) :
    (∫ t in a..b, curvatureDensity K t * inner ℝ (tangent t) e) =
      boundaryCoordinate K e b - boundaryCoordinate K e a := by
  have hAC : AbsolutelyContinuousOnInterval (boundaryCoordinate K e) a b :=
    (boundaryCoordinate_lipschitz K hw e).lipschitzOnWith.absolutelyContinuousOnInterval
  calc
    (∫ t in a..b, curvatureDensity K t * inner ℝ (tangent t) e) =
        ∫ t in a..b, deriv (boundaryCoordinate K e) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [angularSupportPoint_ae_differentiable K hw] with t ht _
      exact (boundaryCoordinate_hasDerivAt K hw e ht).deriv.symm
    _ = boundaryCoordinate K e b - boundaryCoordinate K e a := hAC.integral_deriv_eq_sub

theorem integral_curvature_tangent_coordinate_period (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (e : Plane) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      curvatureDensity K t * inner ℝ (tangent t) e) = 0 := by
  rw [integral_curvature_tangent_coordinate K hw]
  have hX : angularSupportPoint K (2 * Real.pi) = angularSupportPoint K 0 := by
    simpa only [zero_add] using angularSupportPoint_periodic K 0
  simp only [boundaryCoordinate, hX, sub_self]

/-- The cosine coefficient of curvature at frequency one vanishes. -/
theorem curvatureDensity_first_cosine_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    (∫ t in (0 : ℝ)..2 * Real.pi, curvatureDensity K t * Real.cos t) = 0 := by
  simpa [normal, tangent, PiLp.inner_apply, Fin.sum_univ_two] using
    integral_curvature_tangent_coordinate_period K hw (tangent 0)

/-- The sine coefficient of curvature at frequency one vanishes. -/
theorem curvatureDensity_first_sine_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    (∫ t in (0 : ℝ)..2 * Real.pi, curvatureDensity K t * Real.sin t) = 0 := by
  have h := integral_curvature_tangent_coordinate_period K hw (normal 0)
  have he (t : ℝ) : inner ℝ (tangent t) (normal 0) = -Real.sin t := by
    simp [normal, tangent, PiLp.inner_apply, Fin.sum_univ_two]
  simp_rw [he, mul_neg] at h
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- Equal measurable curvature determines the complete boundary
parametrization up to one translation. Absolute continuity rules out a
singular derivative-zero remainder. -/
theorem angularSupportPoint_sub_eq_of_curvature_eq_ae (K J : ConvexBody)
    {wK wJ : ℝ} (hK : HasConstantWidth K.carrier wK)
    (hJ : HasConstantWidth J.carrier wJ)
    (hρ : curvatureDensity K =ᵐ[volume] curvatureDensity J) (t : ℝ) :
    angularSupportPoint K t - angularSupportPoint J t =
      angularSupportPoint K 0 - angularSupportPoint J 0 := by
  let f : ℝ → Plane := fun s => angularSupportPoint K s - angularSupportPoint J s
  have hAC : AbsolutelyContinuousOnInterval f 0 t :=
    ((angularSupportPoint_lipschitz K hK).sub
      (angularSupportPoint_lipschitz J hJ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hf₀ : ∀ᵐ s : ℝ, s ∈ uIcc 0 t → HasDerivAt f 0 s := by
    filter_upwards [angularSupportPoint_ae_differentiable K hK,
      angularSupportPoint_ae_differentiable J hJ, hρ] with s hsK hsJ hsρ _
    have hd := hsK.hasDerivAt.fun_sub hsJ.hasDerivAt
    simpa only [f, angularSupportPoint_deriv_eq K hK hsK,
      angularSupportPoint_deriv_eq J hJ hsJ, hsρ, sub_self] using hd
  obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero hf₀
  exact (hC t (by simp)).trans (hC 0 (by simp)).symm

theorem angularSupport_eq_of_curvature_eq_ae (K J : ConvexBody)
    {wK wJ : ℝ} (hK : HasConstantWidth K.carrier wK)
    (hJ : HasConstantWidth J.carrier wJ)
    (hρ : curvatureDensity K =ᵐ[volume] curvatureDensity J) (t : ℝ) :
    angularSupport K t = angularSupport J t +
      inner ℝ (angularSupportPoint K 0 - angularSupportPoint J 0) (normal t) := by
  have h := congrArg (fun x : Plane => inner ℝ x (normal t))
    (angularSupportPoint_sub_eq_of_curvature_eq_ae K J hK hJ hρ t)
  simp only [inner_sub_left, angularSupportPoint_inner] at h
  rw [inner_sub_left]
  linarith

end Linderholm
