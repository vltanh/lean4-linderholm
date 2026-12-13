module

public import Unrestricted

/-!
# Compared unrestricted supporting results

Six explicit proof bodies, matching the independent Mathlib-only
UnrestrictedChallenge. These include actual containing-triangle area bounds,
but do not assert a fully formalized polygon area-ratio theorem.
Uncompiled source draft; no Comparator or kernel run was performed.
-/

@[expose] public section
noncomputable section

namespace Linderholm.UnrestrictedPalomarDraft

theorem refined_all_containing_triangles (T : RightTriangle)
    (hT : T.Contains UnrestrictedRefinedGeometry.polygon) :
    2 * UnrestrictedRefinedCertificates.certifiedProduct ≤ T.area := by
  exact _root_.Linderholm.UnrestrictedRefinedGeometry.all_containing_right_triangles T hT

theorem refined_actual_upper_triangle :
    ∃ T : RightTriangle, T.Contains UnrestrictedRefinedGeometry.polygon ∧
      T.area = (6368386452502269192021124 : ℝ) := by
  exact _root_.Linderholm.UnrestrictedRefinedGeometry.exists_actual_upper_triangle

theorem refined_strict_comparison :
    (6368386456630823524 / 3142577444171462949 : ℝ) <
      UnrestrictedRefinedCertificates.lowerRatio := by
  norm_num [UnrestrictedRefinedCertificates.lowerRatio]

theorem smooth_set_sandwich :
    UnrestrictedSmoothing.shrink '' UnrestrictedSmoothing.pentagon ⊆
        UnrestrictedSmoothing.smoothedPentagon ∧
      UnrestrictedSmoothing.smoothedPentagon ⊆ UnrestrictedSmoothing.pentagon := by
  exact ⟨_root_.Linderholm.UnrestrictedSmoothing.shrink_image_subset,
    _root_.Linderholm.UnrestrictedSmoothing.smoothedPentagon_subset⟩

theorem smooth_quadratic_form_positive (z v : Plane) (hv : v ≠ 0) :
    0 < UnrestrictedSmoothing.hessianForm z v := by
  exact _root_.Linderholm.UnrestrictedSmoothing.hessianForm_pos z v hv

theorem hypotenuse_stationarity (A B C t : ℝ) :
    2 * (B + 2 * C * t) * t * (1 + t ^ 2) -
        (A + B * t + C * t ^ 2) * (1 + 3 * t ^ 2) =
      C * t ^ 4 - B * t ^ 3 + 3 * (C - A) * t ^ 2 + B * t - A := by
  exact _root_.Linderholm.UnrestrictedGeometryReduction.hypotenuseStationarity_expansion A B C t

end Linderholm.UnrestrictedPalomarDraft
