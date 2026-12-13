/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.UnrestrictedCharts
public import Linderholm.UnrestrictedRefinedCertificates

/-!
# The refined 64-vertex certificate bounds actual containing triangles

Uncompiled source draft. All chart witnesses are realized as points of the
genuine convex hull in Euclidean space. Reflection and the two-chart theorem
then give a lower bound for every actual containing right triangle. A separate
actual triangle supplies the upper bound, with its Lebesgue area identified.

`UnrestrictedRefinedCertificates.polygonArea` is still an algebraic shoelace
value in this module. No theorem below identifies it with the Lebesgue area
of `polygon`, and the ratio statement for that convex hull is not silently
inferred from the scalar shoelace calculation.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.UnrestrictedRefinedGeometry

def toPlane (p : UnrestrictedRefinedCertificates.Point) : Plane := !₂[p.1, p.2]

def vertex (i : Fin 64) : Plane := toPlane (UnrestrictedRefinedCertificates.vertex i)

def polygon : Set Plane := convexHull ℝ (range vertex)

theorem vertex_mem (i : Fin 64) : vertex i ∈ polygon :=
  subset_convexHull ℝ (range vertex) (mem_range_self i)

theorem edgePoint_eq (w : UnrestrictedRefinedCertificates.Witness) :
    toPlane (UnrestrictedRefinedCertificates.edgePoint w) =
      (1 - w.tau) • vertex w.k + w.tau • vertex (w.k + 1) := by
  ext i
  fin_cases i <;> simp [toPlane, vertex, UnrestrictedRefinedCertificates.edgePoint]

theorem edgePoint_mem (w : UnrestrictedRefinedCertificates.Witness)
    (ht : 0 ≤ w.tau ∧ w.tau ≤ 1) : toPlane (UnrestrictedRefinedCertificates.edgePoint w) ∈ polygon := by
  rw [edgePoint_eq]
  exact (convex_convexHull ℝ (range vertex))
    (vertex_mem w.k) (vertex_mem (w.k + 1)) (by linarith [ht.2]) ht.1
    (by ring)

theorem vertex_reflection (i : Fin 64) :
    UnrestrictedCharts.reflection (vertex i) = vertex (UnrestrictedRefinedCertificates.reflectionIndex i) := by
  change UnrestrictedCharts.reflection (toPlane (UnrestrictedRefinedCertificates.vertex i)) =
    toPlane (UnrestrictedRefinedCertificates.vertex
      (UnrestrictedRefinedCertificates.reflectionIndex i))
  rw [UnrestrictedRefinedCertificates.vertex_reflection]
  ext j
  fin_cases j <;> simp [toPlane, UnrestrictedCharts.reflection]

theorem polygon_reflection :
    ∀ z ∈ polygon, UnrestrictedCharts.reflection z ∈ polygon :=
  UnrestrictedCharts.convexHull_reflection vertex
    (fun i => ⟨UnrestrictedRefinedCertificates.reflectionIndex i, vertex_reflection i⟩)

theorem raw_inner_X (s t : ℝ) (w : UnrestrictedRefinedCertificates.Witness) :
    inner ℝ (toPlane (UnrestrictedRefinedCertificates.edgePoint w) - vertex w.i) (UnrestrictedCharts.rawU s t) =
      UnrestrictedRefinedCertificates.X s w t := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, toPlane, vertex,
    UnrestrictedCharts.rawU, UnrestrictedRefinedCertificates.X, UnrestrictedRefinedCertificates.x₀, UnrestrictedRefinedCertificates.x₁]
  <;> ring

theorem raw_inner_Y (s t : ℝ) (w : UnrestrictedRefinedCertificates.Witness) :
    inner ℝ (toPlane (UnrestrictedRefinedCertificates.edgePoint w) - vertex w.j) (UnrestrictedCharts.rawV s t) =
      UnrestrictedRefinedCertificates.Y s w t := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, toPlane, vertex,
    UnrestrictedCharts.rawV, UnrestrictedRefinedCertificates.Y, UnrestrictedRefinedCertificates.y₀, UnrestrictedRefinedCertificates.y₁]
  <;> ring

theorem two_chart_certificate :
    UnrestrictedCharts.TwoChartCertificate polygon UnrestrictedRefinedCertificates.certifiedProduct := by
  intro s hs t ht
  obtain ⟨w, htau, hx, hy, hprod⟩ := UnrestrictedRefinedCertificates.chart_certificate hs ht.1 ht.2
  refine ⟨vertex w.i, vertex_mem w.i, vertex w.j, vertex_mem w.j,
    toPlane (UnrestrictedRefinedCertificates.edgePoint w), edgePoint_mem w htau, ?_, ?_, ?_⟩
  · simpa only [raw_inner_X] using hx
  · simpa only [raw_inner_Y] using hy
  · simpa only [raw_inner_X, raw_inner_Y] using hprod

/-- Every actual containing right triangle satisfies the exact absolute area
bound. There is no constant-width, orientation, aspect, or placement premise. -/
theorem all_containing_right_triangles (T : RightTriangle)
    (hT : T.Contains polygon) : 2 * UnrestrictedRefinedCertificates.certifiedProduct ≤ T.area :=
  UnrestrictedCharts.triangle_area_lower_bound polygon_reflection two_chart_certificate T hT

/-- The uniform integer gap yields a strict threshold for every triangle.
The rational constant here is not identified with the polygon's measure. -/
theorem strict_area_threshold (T : RightTriangle) (hT : T.Contains polygon) :
    UnrestrictedRefinedCertificates.lowerRatio * UnrestrictedRefinedCertificates.polygonArea < T.area := by
  have hlow := all_containing_right_triangles T hT
  have hratio : UnrestrictedRefinedCertificates.lowerRatio * UnrestrictedRefinedCertificates.polygonArea = 2 * UnrestrictedRefinedCertificates.targetProduct := by
    norm_num [UnrestrictedRefinedCertificates.lowerRatio, UnrestrictedRefinedCertificates.polygonArea, UnrestrictedRefinedCertificates.targetProduct]
  rw [hratio]
  have hgap := UnrestrictedRefinedCertificates.uniform_product_gap
  linarith

theorem upperLegCoordinate_pos : 0 < UnrestrictedRefinedCertificates.upperLegCoordinate := by
  norm_num [UnrestrictedRefinedCertificates.upperLegCoordinate, UnrestrictedRefinedCertificates.baseHalfWidth, UnrestrictedRefinedCertificates.roofHeight]

def upperTriangle : RightTriangle where
  vertex := !₂[0, -UnrestrictedRefinedCertificates.baseHalfWidth]
  leg₁ := !₂[UnrestrictedRefinedCertificates.upperLegCoordinate, UnrestrictedRefinedCertificates.upperLegCoordinate]
  leg₂ := !₂[-UnrestrictedRefinedCertificates.upperLegCoordinate, UnrestrictedRefinedCertificates.upperLegCoordinate]
  leg₁_ne_zero := by
    intro h
    have hx := congrArg (fun x : Plane => x 0) h
    simp at hx
    exact ne_of_gt upperLegCoordinate_pos hx
  leg₂_ne_zero := by
    intro h
    have hy := congrArg (fun x : Plane => x 1) h
    simp at hy
    exact ne_of_gt upperLegCoordinate_pos hy
  orthogonal := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    <;> ring

theorem mem_upperTriangle (z : Plane)
    (hx : |z 0| ≤ z 1 + UnrestrictedRefinedCertificates.baseHalfWidth)
    (hy : z 1 ≤ UnrestrictedRefinedCertificates.roofHeight) : z ∈ upperTriangle.carrier := by
  obtain ⟨hxl, hxr⟩ := abs_le.mp hx
  have hd : 0 < 2 * UnrestrictedRefinedCertificates.upperLegCoordinate := by
    have h := upperLegCoordinate_pos
    positivity
  refine ⟨(z 1 + UnrestrictedRefinedCertificates.baseHalfWidth + z 0) / (2 * UnrestrictedRefinedCertificates.upperLegCoordinate),
    (z 1 + UnrestrictedRefinedCertificates.baseHalfWidth - z 0) / (2 * UnrestrictedRefinedCertificates.upperLegCoordinate),
    div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le, ?_, ?_⟩
  · rw [← add_div]
    apply (div_le_one hd).2
    dsimp [UnrestrictedRefinedCertificates.upperLegCoordinate]
    linarith
  · ext i
    fin_cases i <;> simp [upperTriangle] <;>
      field_simp [ne_of_gt upperLegCoordinate_pos] <;> ring

theorem triangle_carrier_convex (T : RightTriangle) : Convex ℝ T.carrier := by
  intro x hx y hy a b ha hb hab
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hx
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hy
  refine ⟨a * p + b * r, a * q + b * s,
    add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hr),
    add_nonneg (mul_nonneg ha hq) (mul_nonneg hb hs), ?_, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left hpq ha
    have h₂ := mul_le_mul_of_nonneg_left hrs hb
    nlinarith
  · calc
      a • (T.vertex + p • T.leg₁ + q • T.leg₂) +
          b • (T.vertex + r • T.leg₁ + s • T.leg₂) =
        (a + b) • T.vertex + (a * p + b * r) • T.leg₁ +
          (a * q + b * s) • T.leg₂ := by module
      _ = T.vertex + (a * p + b * r) • T.leg₁ +
          (a * q + b * s) • T.leg₂ := by rw [hab, one_smul]

theorem upperTriangle_contains : upperTriangle.Contains polygon := by
  apply convexHull_min _ (triangle_carrier_convex upperTriangle)
  rintro _ ⟨i, rfl⟩
  have h := UnrestrictedRefinedCertificates.upper_vertex_bounds i
  exact mem_upperTriangle (vertex i) h.1 h.2

/-- This upper bound is the genuine Lebesgue area of the explicit triangle. -/
theorem upperTriangle_area : upperTriangle.area = UnrestrictedRefinedCertificates.upperLegCoordinate ^ 2 := by
  have hd : (TriangleMeasure.legMatrix upperTriangle).det =
      2 * UnrestrictedRefinedCertificates.upperLegCoordinate ^ 2 := by
    rw [TriangleMeasure.legMatrix_det]
    simp [upperTriangle]
    <;> ring
  rw [RightTriangle.area_eq_half_leg_product,
    ← TriangleMeasure.legMatrix_abs_det, hd,
    abs_of_nonneg (by positivity : 0 ≤ 2 * UnrestrictedRefinedCertificates.upperLegCoordinate ^ 2)]
  ring

theorem exists_actual_upper_triangle :
    ∃ T : RightTriangle, T.Contains polygon ∧
      T.area = (6368386452502269192021124 : ℝ) := by
  refine ⟨upperTriangle, upperTriangle_contains, ?_⟩
  rw [upperTriangle_area]
  exact UnrestrictedRefinedCertificates.upper_triangle_area_value

end Linderholm.UnrestrictedRefinedGeometry
