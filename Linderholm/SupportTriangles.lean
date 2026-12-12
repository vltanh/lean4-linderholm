/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.Geometry
public import Linderholm.SupportModel

/-!
# Actual supporting right triangles

This uncompiled draft constructs a genuine RightTriangle from three support
values of an arbitrary positive-constant-width ConvexBody. In particular,
the supporting-triangle parameter is no longer only an abstract scalar.

The final norm-product identity is the Euclidean base-times-height expression.
The separate TriangleArea module identifies it with the Lebesgue-area
definition. No area identity is assumed here.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.SupportTriangles

/-- The positively oriented unit tangent to the unit normal. -/
def tangent (θ : ℝ) : Plane := !₂[-Real.sin θ, Real.cos θ]

theorem tangent_eq_normal (θ : ℝ) :
    tangent θ = normal (θ + Real.pi / 2) := by
  ext i
  fin_cases i <;> simp [tangent, normal, Real.cos_add, Real.sin_add]

theorem tangent_norm (θ : ℝ) : ‖tangent θ‖ = 1 := by
  rw [tangent_eq_normal]
  exact normal_norm _

theorem normal_inner_self (θ : ℝ) :
    inner ℝ (normal θ) (normal θ) = 1 := by
  simpa [normal, PiLp.inner_apply, Fin.sum_univ_two, pow_two] using
    Real.cos_sq_add_sin_sq θ

theorem tangent_inner_self (θ : ℝ) :
    inner ℝ (tangent θ) (tangent θ) = 1 := by
  rw [tangent_eq_normal]
  exact normal_inner_self _

theorem normal_inner_tangent (θ : ℝ) :
    inner ℝ (normal θ) (tangent θ) = 0 := by
  simp [normal, tangent, PiLp.inner_apply, Fin.sum_univ_two]
  <;> ring

theorem tangent_inner_normal (θ : ℝ) :
    inner ℝ (tangent θ) (normal θ) = 0 := by
  rw [real_inner_comm]
  exact normal_inner_tangent θ

theorem normal_add (θ α : ℝ) :
    normal (θ + α) =
      Real.cos α • normal θ + Real.sin α • tangent θ := by
  ext i
  fin_cases i <;>
    simp [normal, tangent, Real.cos_add, Real.sin_add] <;> ring

theorem inner_normal_add (x : Plane) (θ α : ℝ) :
    inner ℝ x (normal (θ + α)) =
      Real.cos α * inner ℝ x (normal θ) +
        Real.sin α * inner ℝ x (tangent θ) := by
  rw [normal_add]
  simp [inner_add_right, inner_smul_right]

/-- Every vector is recovered from its two orthonormal coordinates. -/
theorem frame_reconstruct (θ : ℝ) (x : Plane) :
    x = inner ℝ x (normal θ) • normal θ +
      inner ℝ x (tangent θ) • tangent θ := by
  have h₀ := congrArg (fun y : ℝ => x 0 * y) (Real.cos_sq_add_sin_sq θ)
  have h₁ := congrArg (fun y : ℝ => x 1 * y) (Real.cos_sq_add_sin_sq θ)
  ext i
  fin_cases i <;> simp [normal, tangent, PiLp.inner_apply, Fin.sum_univ_two] <;>
    nlinarith

def corner (K : ConvexBody) (θ : ℝ) : Plane :=
  -(support K.carrier (-normal θ)) • normal θ +
    -(support K.carrier (-tangent θ)) • tangent θ

def numerator (K : ConvexBody) (θ α : ℝ) : ℝ :=
  support K.carrier (normal (θ + α)) +
    Real.cos α * support K.carrier (-normal θ) +
    Real.sin α * support K.carrier (-tangent θ)

theorem numerator_eq_supportModel (K : ConvexBody) (θ α : ℝ) :
    numerator K θ α =
      SupportModel.numerator (fun u => support K.carrier (normal u)) θ α := by
  unfold numerator SupportModel.numerator
  rw [normal_add_pi]
  have h : normal (θ + 3 * Real.pi / 2) = -tangent θ := by
    rw [tangent_eq_normal]
    have he : θ + 3 * Real.pi / 2 = (θ + Real.pi / 2) + Real.pi := by ring
    rw [he, normal_add_pi]
  rw [h]

theorem inner_corner_normal (K : ConvexBody) (θ : ℝ) :
    inner ℝ (corner K θ) (normal θ) =
      -support K.carrier (-normal θ) := by
  simp [corner, inner_add_left, inner_smul_left,
    normal_inner_self, tangent_inner_normal]

theorem inner_corner_tangent (K : ConvexBody) (θ : ℝ) :
    inner ℝ (corner K θ) (tangent θ) =
      -support K.carrier (-tangent θ) := by
  simp [corner, inner_add_left, inner_smul_left,
    tangent_inner_self, normal_inner_tangent]

/-- A width-w body forces each supporting-triangle altitude to be at least w. -/
theorem width_le_numerator (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (θ α : ℝ)
    (hc : 0 ≤ Real.cos α) (hs : 0 ≤ Real.sin α) :
    w ≤ numerator K θ α := by
  have hneg :
      support K.carrier (-normal (θ + α)) ≤
        Real.cos α * support K.carrier (-normal θ) +
          Real.sin α * support K.carrier (-tangent θ) := by
    apply (support_le_iff K _ _).2
    intro x hx
    have hu := mul_le_mul_of_nonneg_left
      (inner_le_support K (-normal θ) x hx) hc
    have hv := mul_le_mul_of_nonneg_left
      (inner_le_support K (-tangent θ) x hx) hs
    have hdecomp := inner_normal_add x θ α
    simp only [inner_neg_right] at hu hv ⊢
    nlinarith
  have hwidth := hw (normal (θ + α)) (normal_norm _)
  unfold directionalWidth at hwidth
  unfold numerator
  linarith

theorem numerator_pos (K : ConvexBody) {w : ℝ} (hwpos : 0 < w)
    (hw : HasConstantWidth K.carrier w) (θ α : ℝ)
    (hc : 0 ≤ Real.cos α) (hs : 0 ≤ Real.sin α) :
    0 < numerator K θ α :=
  hwpos.trans_le (width_le_numerator K hw θ α hc hs)

/-- Positive sine and cosine specify the acute-angle range geometrically. -/
def triangle (K : ConvexBody) {w : ℝ} (hwpos : 0 < w)
    (hw : HasConstantWidth K.carrier w) (θ α : ℝ)
    (hc : 0 < Real.cos α) (hs : 0 < Real.sin α) : RightTriangle where
  vertex := corner K θ
  leg₁ := (numerator K θ α / Real.cos α) • normal θ
  leg₂ := (numerator K θ α / Real.sin α) • tangent θ
  leg₁_ne_zero := by
    apply smul_ne_zero
    · exact ne_of_gt (div_pos (numerator_pos K hwpos hw θ α hc.le hs.le) hc)
    · intro h
      have hn := normal_norm θ
      simpa [h] using hn
  leg₂_ne_zero := by
    apply smul_ne_zero
    · exact ne_of_gt (div_pos (numerator_pos K hwpos hw θ α hc.le hs.le) hs)
    · intro h
      have hn := tangent_norm θ
      simpa [h] using hn
  orthogonal := by
    simp [inner_smul_left, inner_smul_right, normal_inner_tangent]

/-- The three support halfplanes really contain the given body in a triangle. -/
theorem contains (K : ConvexBody) {w : ℝ} (hwpos : 0 < w)
    (hw : HasConstantWidth K.carrier w) (θ α : ℝ)
    (hc : 0 < Real.cos α) (hs : 0 < Real.sin α) :
    (triangle K hwpos hw θ α hc hs).Contains K.carrier := by
  intro x hx
  let X : ℝ := inner ℝ x (normal θ) + support K.carrier (-normal θ)
  let Y : ℝ := inner ℝ x (tangent θ) + support K.carrier (-tangent θ)
  let H : ℝ := numerator K θ α
  have hH : 0 < H := numerator_pos K hwpos hw θ α hc.le hs.le
  have hX : 0 ≤ X := by
    have hu := inner_le_support K (-normal θ) x hx
    simp only [inner_neg_right] at hu
    dsimp [X]
    linarith
  have hY : 0 ≤ Y := by
    have hv := inner_le_support K (-tangent θ) x hx
    simp only [inner_neg_right] at hv
    dsimp [Y]
    linarith
  have hsum : Real.cos α * X + Real.sin α * Y ≤ H := by
    have hn := inner_le_support K (normal (θ + α)) x hx
    rw [inner_normal_add] at hn
    dsimp [X, Y, H, numerator]
    nlinarith
  refine ⟨Real.cos α * X / H, Real.sin α * Y / H,
    div_nonneg (mul_nonneg hc.le hX) hH.le,
    div_nonneg (mul_nonneg hs.le hY) hH.le, ?_, ?_⟩
  · rw [← add_div]
    exact (div_le_iff₀ hH).2 (by simpa using hsum)
  · have hxscale : (Real.cos α * X / H) * (H / Real.cos α) = X := by
      field_simp [ne_of_gt hc, ne_of_gt hH] <;> ring
    have hyscale : (Real.sin α * Y / H) * (H / Real.sin α) = Y := by
      field_simp [ne_of_gt hs, ne_of_gt hH] <;> ring
    change x = corner K θ +
      (Real.cos α * X / H) • ((H / Real.cos α) • normal θ) +
      (Real.sin α * Y / H) • ((H / Real.sin α) • tangent θ)
    rw [smul_smul, smul_smul, hxscale, hyscale]
    calc
      x = inner ℝ x (normal θ) • normal θ +
          inner ℝ x (tangent θ) • tangent θ := frame_reconstruct θ x
      _ = corner K θ + X • normal θ + Y • tangent θ := by
        dsimp [corner, X, Y]
        module

theorem leg₁_norm (K : ConvexBody) {w : ℝ} (hwpos : 0 < w)
    (hw : HasConstantWidth K.carrier w) (θ α : ℝ)
    (hc : 0 < Real.cos α) (hs : 0 < Real.sin α) :
    ‖(triangle K hwpos hw θ α hc hs).leg₁‖ =
      numerator K θ α / Real.cos α := by
  simp [triangle, norm_smul, normal_norm, Real.norm_eq_abs,
    abs_of_pos (div_pos (numerator_pos K hwpos hw θ α hc.le hs.le) hc)]

theorem leg₂_norm (K : ConvexBody) {w : ℝ} (hwpos : 0 < w)
    (hw : HasConstantWidth K.carrier w) (θ α : ℝ)
    (hc : 0 < Real.cos α) (hs : 0 < Real.sin α) :
    ‖(triangle K hwpos hw θ α hc hs).leg₂‖ =
      numerator K θ α / Real.sin α := by
  simp [triangle, norm_smul, tangent_norm, Real.norm_eq_abs,
    abs_of_pos (div_pos (numerator_pos K hwpos hw θ α hc.le hs.le) hs)]

/-- Exact base-times-height expression for the constructed triangle. -/
theorem half_leg_product (K : ConvexBody) {w : ℝ} (hwpos : 0 < w)
    (hw : HasConstantWidth K.carrier w) (θ α : ℝ)
    (hc : 0 < Real.cos α) (hs : 0 < Real.sin α) :
    ‖(triangle K hwpos hw θ α hc hs).leg₁‖ *
        ‖(triangle K hwpos hw θ α hc hs).leg₂‖ / 2 =
      numerator K θ α ^ 2 / Real.sin (2 * α) := by
  rw [leg₁_norm, leg₂_norm, Real.sin_two_mul]
  field_simp [ne_of_gt hc, ne_of_gt hs]
  <;> ring

theorem isosceles_of_cos_eq_sin (K : ConvexBody) {w : ℝ} (hwpos : 0 < w)
    (hw : HasConstantWidth K.carrier w) (θ α : ℝ)
    (hc : 0 < Real.cos α) (hs : 0 < Real.sin α)
    (hcs : Real.cos α = Real.sin α) :
    (triangle K hwpos hw θ α hc hs).Isosceles := by
  unfold RightTriangle.Isosceles
  rw [leg₁_norm, leg₂_norm, hcs]

theorem exists_supporting_isosceles (K : ConvexBody)
    (hw : PositiveConstantWidth K) (θ : ℝ) :
    ∃ T : RightTriangle, T.Isosceles ∧ T.Contains K.carrier := by
  obtain ⟨w, hwpos, hw⟩ := hw
  have hc : 0 < Real.cos (Real.pi / 4) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hs : 0 < Real.sin (Real.pi / 4) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  refine ⟨triangle K hwpos hw θ (Real.pi / 4) hc hs, ?_,
    contains K hwpos hw θ (Real.pi / 4) hc hs⟩
  apply isosceles_of_cos_eq_sin
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]

end Linderholm.SupportTriangles
