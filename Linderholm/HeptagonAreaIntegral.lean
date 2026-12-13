/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonSupport
public import Linderholm.CurvatureRepresentation
public import Linderholm.SupportArea

/-!
# Exact curvature integral of the actual seven-disk body

The support points and the a.e. curvature are obtained
from the geometric support cells. Their integral is evaluated by a finite
partition into seven vertex intervals and seven circular-arc intervals.
No asserted area formula is built into this calculation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Linderholm.HeptagonSupport

open SupportTriangles

theorem supportPoint_vertex_cell (k : ℤ) {t : ℝ}
    (htₗ : -heptagonL ≤ t) (htᵤ : t ≤ heptagonL) :
    angularSupportPoint heptagonBody (angle k + t) = vertex k := by
  symm
  apply supportPoint_unique heptagonBody reuleauxHeptagon_constantWidth
    (normal_norm _) (vertex_mem k)
  exact (vertex_inner k t).trans (support_vertex_cell k htₗ htᵤ).symm

theorem supportPoint_arc_cell (k : ℤ) {t : ℝ}
    (htₗ : heptagonL ≤ t) (htᵤ : t ≤ 3 * heptagonL) :
    angularSupportPoint heptagonBody (angle k + t) =
      vertex (k + 4) + normal (angle k + t) := by
  symm
  apply supportPoint_unique heptagonBody reuleauxHeptagon_constantWidth
    (normal_norm _) (arc_mem k htₗ htᵤ)
  change _ = support reuleauxHeptagon (normal (angle k + t))
  rw [inner_add_left, arc_center_inner, real_inner_self_eq_norm_sq, normal_norm,
    support_arc_cell k htₗ htᵤ]
  ring

theorem curvature_vertex_cell (k : ℤ) {t : ℝ}
    (htₗ : -heptagonL < t) (htᵤ : t < heptagonL) :
    curvatureDensity heptagonBody (angle k + t) = 0 := by
  have hlocal : angularSupportPoint heptagonBody =ᶠ[𝓝 (angle k + t)]
      (fun _ => vertex k) := by
    filter_upwards [Ioo_mem_nhds (a := angle k - heptagonL)
      (b := angle k + heptagonL) (by linarith) (by linarith)] with x hx
    have h := supportPoint_vertex_cell k (t := x - angle k)
      (by linarith [hx.1]) (by linarith [hx.2])
    simpa only [show angle k + (x - angle k) = x by ring] using h
  have hd := (hasDerivAt_const (angle k + t) (vertex k)).congr_of_eventuallyEq hlocal
  simp only [curvatureDensity, hd.deriv, inner_zero_left]

theorem curvature_arc_cell (k : ℤ) {t : ℝ}
    (htₗ : heptagonL < t) (htᵤ : t < 3 * heptagonL) :
    curvatureDensity heptagonBody (angle k + t) = 1 := by
  have hlocal : angularSupportPoint heptagonBody =ᶠ[𝓝 (angle k + t)]
      (fun x => vertex (k + 4) + normal x) := by
    filter_upwards [Ioo_mem_nhds (a := angle k + heptagonL)
      (b := angle k + 3 * heptagonL) (by linarith) (by linarith)] with x hx
    have h := supportPoint_arc_cell k (t := x - angle k)
      (by linarith [hx.1]) (by linarith [hx.2])
    simpa only [show angle k + (x - angle k) = x by ring] using h
  have hd : HasDerivAt (fun x => vertex (k + 4) + normal x)
      (tangent (angle k + t)) (angle k + t) := by
    exact (normal_hasDerivAt (angle k + t)).const_add (vertex (k + 4))
  rw [curvatureDensity, (hd.congr_of_eventuallyEq hlocal).deriv, tangent_inner_self]

def areaIntegrand (x : ℝ) : ℝ :=
  angularSupport heptagonBody x * curvatureDensity heptagonBody x

theorem areaIntegrand_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable areaIntegrand volume a b := by
  exact (curvatureDensity_intervalIntegrable heptagonBody
    reuleauxHeptagon_constantWidth a b).continuousOn_mul
      (angularSupport_continuous heptagonBody).continuousOn

theorem integral_vertex_cell (k : ℤ) :
    (∫ x in (angle k - heptagonL)..(angle k + heptagonL), areaIntegrand x) = 0 := by
  calc
    _ = ∫ _x in (angle k - heptagonL)..(angle k + heptagonL), (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith [heptagonL_pos])
      intro x hx
      have hr := curvature_vertex_cell k (t := x - angle k)
        (by linarith [hx.1]) (by linarith [hx.2])
      rw [show angle k + (x - angle k) = x by ring] at hr
      simp only [areaIntegrand, hr, mul_zero]
    _ = 0 := by simp

theorem integral_arc_cell (k : ℤ) :
    (∫ x in (angle k + heptagonL)..(angle k + 3 * heptagonL), areaIntegrand x) =
      heptagonP - 2 * heptagonCircumradius * Real.sin heptagonL := by
  have hc :
      (∫ x in (angle k + heptagonL)..(angle k + 3 * heptagonL), areaIntegrand x) =
      ∫ x in (angle k + heptagonL)..(angle k + 3 * heptagonL),
        (1 - heptagonCircumradius * Real.cos (x - angle k - heptagonP)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith [heptagonL_pos])
    intro x hx
    have hr := curvature_arc_cell k (t := x - angle k)
      (by linarith [hx.1]) (by linarith [hx.2])
    have hs := support_arc_cell k (t := x - angle k)
      (by linarith [hx.1]) (by linarith [hx.2])
    rw [show angle k + (x - angle k) = x by ring] at hr hs
    change support reuleauxHeptagon (normal x) * curvatureDensity heptagonBody x = _
    rw [hr, mul_one, hs]
  rw [hc]
  have hd (x : ℝ) : HasDerivAt
      (fun y : ℝ => y - heptagonCircumradius * Real.sin (y - angle k - heptagonP))
      (1 - heptagonCircumradius * Real.cos (x - angle k - heptagonP)) x := by
    have ha := ((hasDerivAt_id x).sub_const (angle k)).sub_const heptagonP
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id x).fun_sub (ha.sin.const_mul heptagonCircumradius)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (show IntervalIntegrable
      (fun x => 1 - heptagonCircumradius * Real.cos (x - angle k - heptagonP))
      volume (angle k + heptagonL) (angle k + 3 * heptagonL) from
      (by fun_prop : Continuous (fun x : ℝ =>
        1 - heptagonCircumradius * Real.cos (x - angle k - heptagonP))).intervalIntegrable _ _)]
  rw [p_eq_two_l]
  have h₁ : angle k + 3 * heptagonL - angle k - 2 * heptagonL = heptagonL := by ring
  have h₂ : angle k + heptagonL - angle k - 2 * heptagonL = -heptagonL := by ring
  rw [h₁, h₂, Real.sin_neg]
  ring

theorem angle_successor (k : ℤ) :
    angle (k + 1) - heptagonL = angle k + 3 * heptagonL := by
  unfold angle
  push_cast
  rw [p_eq_two_l]
  ring

theorem integral_cell (k : ℤ) :
    (∫ x in (angle k - heptagonL)..(angle (k + 1) - heptagonL), areaIntegrand x) =
      heptagonP - 2 * heptagonCircumradius * Real.sin heptagonL := by
  rw [angle_successor]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (areaIntegrand_intervalIntegrable (angle k - heptagonL) (angle k + heptagonL))
    (areaIntegrand_intervalIntegrable (angle k + heptagonL) (angle k + 3 * heptagonL))]
  rw [integral_vertex_cell, integral_arc_cell, zero_add]

theorem integral_cells (n : ℕ) :
    (∫ x in (-heptagonL)..(angle (n : ℤ) - heptagonL), areaIntegrand x) =
      n * (heptagonP - 2 * heptagonCircumradius * Real.sin heptagonL) := by
  induction n with
  | zero => simp [angle]
  | succ n ih =>
      simp only [Nat.cast_succ]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (areaIntegrand_intervalIntegrable (-heptagonL) (angle (n : ℤ) - heptagonL))
        (areaIntegrand_intervalIntegrable (angle (n : ℤ) - heptagonL)
          (angle ((n : ℤ) + 1) - heptagonL))]
      rw [ih, integral_cell]
      push_cast
      ring

theorem areaIntegrand_periodic : Function.Periodic areaIntegrand (2 * Real.pi) := by
  intro x
  unfold areaIntegrand
  rw [angularSupport_periodic heptagonBody x, curvatureDensity_periodic heptagonBody x]

/-- An exact integral of the genuine support and curvature, prior to the
general theorem identifying this integral with Lebesgue area. -/
theorem curvature_area_integral :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      angularSupport heptagonBody x * curvatureDensity heptagonBody x) =
        2 * heptagonArea := by
  have h := integral_cells 7
  change (∫ x in (-heptagonL)..(angle (7 : ℤ) - heptagonL), areaIntegrand x) =
    7 * (heptagonP - 2 * heptagonCircumradius * Real.sin heptagonL) at h
  have ha : angle (7 : ℤ) - heptagonL = -heptagonL + 2 * Real.pi := by
    unfold angle heptagonP
    norm_num
    <;> ring
  rw [ha] at h
  have hshift := areaIntegrand_periodic.intervalIntegral_add_eq (0 : ℝ) (-heptagonL)
  simp only [zero_add] at hshift
  change (∫ x in (0 : ℝ)..(2 * Real.pi), areaIntegrand x) = _
  rw [hshift, h]
  unfold heptagonArea heptagonP heptagonCircumradius
  rw [Real.tan_eq_sin_div_cos]
  field_simp [ne_of_gt heptagon_cos_pos]
  <;> ring

end Linderholm.HeptagonSupport

namespace Linderholm

/-- Actual Lebesgue area of the concrete seven-disk intersection. -/
theorem reuleauxHeptagon_area : planarArea reuleauxHeptagon = heptagonArea := by
  have h := area_eq_half_integral_support_curvature heptagonBody
    reuleauxHeptagon_constantWidth
  rw [HeptagonSupport.curvature_area_integral] at h
  change planarArea reuleauxHeptagon = _ at h
  nlinarith

/-- All geometric facts about the named reference body, with no assumed
support function, width, or area. -/
theorem heptagonGeometricFacts : HeptagonGeometricFacts :=
  ⟨reuleauxHeptagon_compact, reuleauxHeptagon_convex,
    reuleauxHeptagon_interior_nonempty, reuleauxHeptagon_constantWidth,
    reuleauxHeptagon_area⟩

end Linderholm
