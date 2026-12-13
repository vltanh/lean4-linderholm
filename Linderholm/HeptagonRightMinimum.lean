/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonContactCells
public import Linderholm.HeptagonAreaIntegral
public import Linderholm.SupportExhaustion

/-!
# Exact minimum right-triangle area of the actual heptagon

Every acute aspect either loses immediately to a concrete comparison
triangle, or lies in the narrow contact strip. At such an aspect, compactness
gives an orientation minimum. The complete closed-cell exhaustion reduces
that minimum to B1 or its reflected copy. Cauchy--Schwarz and the proved
global scalar-profile minimum then give the exact lower bound.

The cofinal support-family theorem transfers this result to every genuine
containing right triangle. A genuine triangle attains equality. All source
remains an uncompiled draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.HeptagonRight

theorem rootArea_min {z y : ℝ} (hz : RootSpecification z) (hy : 79 / 100 ≤ y) :
    rootArea z ≤ rootArea y := by
  rw [profile_area_identity hz.pos, profile_area_identity (by linarith : 0 < y)]
  exact mul_le_mul_of_nonneg_right (hz.profile_min hy) heptagonArea_pos.le

theorem b1_numerator_lower {t a : ℝ} (hcell : B1 t a)
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) :
    heptagonH (Real.tan a) ≤ numerator t a := by
  let z := Real.tan a
  have hacute := acute_of_strip ha
  have hangle : Real.arctan z = a := arctan_tan_small hacute.1 hacute.2
  have hc : Real.cos a = 1 / HeptagonRoot.U z := by
    rw [← hangle, Real.cos_arctan]
    rfl
  have hs : Real.sin a = z / HeptagonRoot.U z := by
    rw [← hangle, Real.sin_arctan]
    rfl
  let F := (z - heptagonD) * Real.cos t + heptagonE * Real.sin t
  let G := (z - heptagonD) * Real.sin t - heptagonE * Real.cos t
  have hcircle : F ^ 2 + G ^ 2 = HeptagonRoot.V z ^ 2 := by
    have h₁ := congrArg (fun q : ℝ => (z - heptagonD) ^ 2 * q) (Real.cos_sq_add_sin_sq t)
    have h₂ := congrArg (fun q : ℝ => heptagonE ^ 2 * q) (Real.cos_sq_add_sin_sq t)
    dsimp [F, G]
    nlinarith [HeptagonRoot.v_sq z, heptagonDE_identity]
  have hF : F ≤ HeptagonRoot.V z := by
    nlinarith [HeptagonRoot.v_pos z, sq_nonneg G]
  have hu := HeptagonRoot.u_pos z
  have hvalue : numerator t a = (HeptagonRoot.U z + z - F) / HeptagonRoot.U z := by
    rw [b1_formula_closed hcell.1.le hcell.2.1.le hcell.2.2.1.le hcell.2.2.2.le, hc, hs]
    dsimp [F]
    field_simp [ne_of_gt hu]
    <;> ring
  rw [hvalue]
  change (HeptagonRoot.U z + z - HeptagonRoot.V z) / HeptagonRoot.U z ≤ _
  exact div_le_div_of_nonneg_right (by linarith) hu.le

theorem b1_area_lower {z t a : ℝ} (hz : RootSpecification z) (hcell : B1 t a)
    (ha : 3 * heptagonL < a ∧ a < 4 * heptagonL) :
    rootArea z ≤ numerator t a ^ 2 / Real.sin (2 * a) := by
  have hy : 79 / 100 ≤ Real.tan a := (tan_strip_lower ha).le
  have hypos : 0 < Real.tan a := by linarith
  have hacute := acute_of_strip ha
  have hangle := arctan_tan_small hacute.1 hacute.2
  have hden : 0 < Real.sin (2 * a) := by linarith [(sin_double_strip ha).1]
  have hlower := b1_numerator_lower hcell ha
  have hpositive := heptagonH_pos hypos
  have hsquare : heptagonH (Real.tan a) ^ 2 ≤ numerator t a ^ 2 := by nlinarith
  have hprofile : rootArea (Real.tan a) =
      heptagonH (Real.tan a) ^ 2 / Real.sin (2 * a) := by
    rw [profile_area_identity hypos]
    unfold rightConstantAt heptagonS heptagonAlpha
    rw [hangle]
    field_simp [ne_of_gt hden, ne_of_gt heptagonArea_pos]
    <;> ring
  calc
    rootArea z ≤ rootArea (Real.tan a) := rootArea_min hz hy
    _ = heptagonH (Real.tan a) ^ 2 / Real.sin (2 * a) := hprofile
    _ ≤ numerator t a ^ 2 / Real.sin (2 * a) :=
      div_le_div_of_nonneg_right hsquare hden.le

theorem area_reflection (t a : ℝ) :
    numerator (5 * heptagonL - t) (Real.pi / 2 - a) ^ 2 /
        Real.sin (2 * (Real.pi / 2 - a)) = numerator t a ^ 2 / Real.sin (2 * a) := by
  rw [numerator_reflection,
    show 2 * (Real.pi / 2 - a) = Real.pi - 2 * a by ring, Real.sin_pi_sub]

/-- All actual support triangles satisfy the exact reference lower bound. -/
theorem support_family_lower {z : ℝ} (hz : RootSpecification z)
    (t a : ℝ) (ha : a ∈ Ioo 0 (Real.pi / 2)) :
    rootArea z ≤ numerator t a ^ 2 / Real.sin (2 * a) := by
  have hcomparison : rootArea z ≤ rootArea (28 / 25) := rootArea_min hz (by norm_num)
  by_cases hsmall : numerator t a ^ 2 / Real.sin (2 * a) ≤ rootArea (28 / 25)
  · have hstrip := small_area_aspect ha hsmall
    obtain ⟨q, hq, hmin⟩ := orientation_minimum a
    have hpositive := numerator_gt_one_in_strip hstrip q
    have hordering := hmin t
    have hsquare : numerator q a ^ 2 ≤ numerator t a ^ 2 := by nlinarith
    have hden : 0 < Real.sin (2 * a) := by linarith [(sin_double_strip hstrip).1]
    have harea : numerator q a ^ 2 / Real.sin (2 * a) ≤
        numerator t a ^ 2 / Real.sin (2 * a) := div_le_div_of_nonneg_right hsquare hden.le
    rcases minimizer_contact hstrip hq hmin (harea.trans hsmall) with hB | hD
    · exact (b1_area_lower hz hB hstrip).trans harea
    · have h := b1_area_lower hz hD (reflected_aspect_strip hstrip)
      rw [area_reflection] at h
      exact h.trans harea
  · exact hcomparison.trans (le_of_not_ge hsmall)

end Linderholm.HeptagonRight

namespace Linderholm

/-- Sharp reference lower bound over all genuine enclosing right triangles,
with a genuine equality triangle. The only parameter hypothesis specifies
the actual unique stationarity root already proved to exist. -/
theorem heptagon_right_exact {z : ℝ} (hz : RootSpecification z) :
    RightExtremal heptagonBody (rightConstantAt z) ∧
      ∃ T : RightTriangle, T.Contains reuleauxHeptagon ∧
        T.area = rightConstantAt z * heptagonArea := by
  have hlower : ∀ T : RightTriangle, T.Contains reuleauxHeptagon →
      HeptagonRight.rootArea z ≤ T.area := by
    apply (SupportExhaustion.lower_bound_iff_support_family heptagonBody
      (by norm_num : (0 : ℝ) < 1) reuleauxHeptagon_constantWidth).2
    intro t a ha
    exact HeptagonRight.support_family_lower hz t a ha
  obtain ⟨T, hc, ha⟩ := HeptagonRight.exists_profile_triangle hz.1.le hz.2.1.le
  rw [HeptagonRight.profile_area_identity hz.pos] at hlower ha
  refine ⟨?_, T, hc, ha⟩
  intro S hS
  have harea : heptagonBody.area = heptagonArea := reuleauxHeptagon_area
  rw [harea]
  exact hlower S hS

theorem rightConstantAt_best {z : ℝ} (hz : RootSpecification z) :
    RightBestConstant (rightConstantAt z) :=
  right_best_of_extremal heptagonBody_positiveConstantWidth (heptagon_right_exact hz).1

end Linderholm
