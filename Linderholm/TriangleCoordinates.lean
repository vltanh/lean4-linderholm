/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.TriangleArea

/-!
# Coordinates and coercive bounds for containing right triangles

The membership test is a closed system of polynomial inequalities in the
vertex and the two legs.  It is used to prove existence of a minimum enclosure
without presupposing that a minimizing triangle exists.

-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm
namespace RightTriangle

theorem leg₁_norm_pos (T : RightTriangle) : 0 < ‖T.leg₁‖ :=
  norm_pos_iff.mpr T.leg₁_ne_zero

theorem leg₂_norm_pos (T : RightTriangle) : 0 < ‖T.leg₂‖ :=
  norm_pos_iff.mpr T.leg₂_ne_zero

theorem vector_eq_zero_of_inner_eq_zero (T : RightTriangle) (x : Plane)
    (ha : inner ℝ x T.leg₁ = 0) (hb : inner ℝ x T.leg₂ = 0) : x = 0 := by
  have hdet : T.leg₁ 0 * T.leg₂ 1 - T.leg₂ 0 * T.leg₁ 1 ≠ 0 := by
    have hp : 0 < |(TriangleMeasure.legMatrix T).det| := by
      rw [TriangleMeasure.legMatrix_abs_det]
      exact mul_pos T.leg₁_norm_pos T.leg₂_norm_pos
    simpa [TriangleMeasure.legMatrix_det] using (abs_pos.mp hp)
  have h₁ : x 0 * T.leg₁ 0 + x 1 * T.leg₁ 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using ha
  have h₂ : x 0 * T.leg₂ 0 + x 1 * T.leg₂ 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using hb
  have hx₀ : x 0 * (T.leg₁ 0 * T.leg₂ 1 - T.leg₂ 0 * T.leg₁ 1) = 0 := by
    linear_combination T.leg₂ 1 * h₁ - T.leg₁ 1 * h₂
  have hx₁ : x 1 * (T.leg₁ 0 * T.leg₂ 1 - T.leg₂ 0 * T.leg₁ 1) = 0 := by
    linear_combination T.leg₁ 0 * h₂ - T.leg₂ 0 * h₁
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp hx₀).resolve_right hdet
  · exact (mul_eq_zero.mp hx₁).resolve_right hdet

theorem frame_reconstruct (T : RightTriangle) (x : Plane) :
    x = (inner ℝ x T.leg₁ / ‖T.leg₁‖ ^ 2) • T.leg₁ +
      (inner ℝ x T.leg₂ / ‖T.leg₂‖ ^ 2) • T.leg₂ := by
  have ha : ‖T.leg₁‖ ≠ 0 := T.leg₁_norm_pos.ne'
  have hb : ‖T.leg₂‖ ≠ 0 := T.leg₂_norm_pos.ne'
  have hrev : inner ℝ T.leg₂ T.leg₁ = 0 := (real_inner_comm _ _).trans T.orthogonal
  apply sub_eq_zero.mp
  apply T.vector_eq_zero_of_inner_eq_zero
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hrev,
      mul_zero, add_zero]
    field_simp [ha, hb]
    simp
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, T.orthogonal, mul_zero, zero_add]
    field_simp [ha, hb]
    simp

theorem inner_leg₁_of_barycentric (T : RightTriangle) (a b : ℝ) :
    inner ℝ ((T.vertex + a • T.leg₁ + b • T.leg₂) - T.vertex) T.leg₁ =
      a * ‖T.leg₁‖ ^ 2 := by
  have hrev : inner ℝ T.leg₂ T.leg₁ = 0 := (real_inner_comm _ _).trans T.orthogonal
  simp [inner_sub_left, inner_add_left, real_inner_smul_left, hrev]

theorem inner_leg₂_of_barycentric (T : RightTriangle) (a b : ℝ) :
    inner ℝ ((T.vertex + a • T.leg₁ + b • T.leg₂) - T.vertex) T.leg₂ =
      b * ‖T.leg₂‖ ^ 2 := by
  simp [inner_sub_left, inner_add_left, inner_smul_left,
    real_inner_self_eq_norm_sq, T.orthogonal]

/-- Division-free closed inequalities for the actual barycentric triangle. -/
theorem mem_carrier_iff (T : RightTriangle) (x : Plane) :
    x ∈ T.carrier ↔
      0 ≤ inner ℝ (x - T.vertex) T.leg₁ ∧
      0 ≤ inner ℝ (x - T.vertex) T.leg₂ ∧
      inner ℝ (x - T.vertex) T.leg₁ * ‖T.leg₂‖ ^ 2 +
          inner ℝ (x - T.vertex) T.leg₂ * ‖T.leg₁‖ ^ 2 ≤
        ‖T.leg₁‖ ^ 2 * ‖T.leg₂‖ ^ 2 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rw [T.inner_leg₁_of_barycentric, T.inner_leg₂_of_barycentric]
    refine ⟨mul_nonneg ha (sq_nonneg _), mul_nonneg hb (sq_nonneg _), ?_⟩
    have h := mul_le_mul_of_nonneg_right hab
      (mul_nonneg (sq_nonneg ‖T.leg₁‖) (sq_nonneg ‖T.leg₂‖))
    nlinarith only [h]
  · rintro ⟨ha, hb, hab⟩
    have hp₁ : 0 < ‖T.leg₁‖ ^ 2 := sq_pos_of_pos T.leg₁_norm_pos
    have hp₂ : 0 < ‖T.leg₂‖ ^ 2 := sq_pos_of_pos T.leg₂_norm_pos
    refine ⟨inner ℝ (x - T.vertex) T.leg₁ / ‖T.leg₁‖ ^ 2,
      inner ℝ (x - T.vertex) T.leg₂ / ‖T.leg₂‖ ^ 2,
      div_nonneg ha hp₁.le, div_nonneg hb hp₂.le, ?_, ?_⟩
    · apply (le_of_mul_le_mul_right ?_ (mul_pos hp₁ hp₂))
      calc
        (inner ℝ (x - T.vertex) T.leg₁ / ‖T.leg₁‖ ^ 2 +
            inner ℝ (x - T.vertex) T.leg₂ / ‖T.leg₂‖ ^ 2) *
            (‖T.leg₁‖ ^ 2 * ‖T.leg₂‖ ^ 2) =
            inner ℝ (x - T.vertex) T.leg₁ * ‖T.leg₂‖ ^ 2 +
              inner ℝ (x - T.vertex) T.leg₂ * ‖T.leg₁‖ ^ 2 := by
          field_simp [ne_of_gt T.leg₁_norm_pos, ne_of_gt T.leg₂_norm_pos]
          <;> ring
        _ ≤ 1 * (‖T.leg₁‖ ^ 2 * ‖T.leg₂‖ ^ 2) := by simpa using hab
    · have he := T.frame_reconstruct (x - T.vertex)
      calc
        x = T.vertex + (x - T.vertex) := by module
        _ = T.vertex +
            (inner ℝ (x - T.vertex) T.leg₁ / ‖T.leg₁‖ ^ 2) • T.leg₁ +
            (inner ℝ (x - T.vertex) T.leg₂ / ‖T.leg₂‖ ^ 2) • T.leg₂ := by
          simpa only [add_assoc] using congrArg (fun y : Plane => T.vertex + y) he

def swap (T : RightTriangle) : RightTriangle where
  vertex := T.vertex
  leg₁ := T.leg₂
  leg₂ := T.leg₁
  leg₁_ne_zero := T.leg₂_ne_zero
  leg₂_ne_zero := T.leg₁_ne_zero
  orthogonal := by simpa [real_inner_comm] using T.orthogonal

theorem swap_carrier (T : RightTriangle) : T.swap.carrier = T.carrier := by
  ext x
  constructor <;> rintro ⟨a, b, ha, hb, hab, hx⟩
  · exact ⟨b, a, hb, ha, by linarith, by simpa [swap, add_assoc, add_comm, add_left_comm] using hx⟩
  · exact ⟨b, a, hb, ha, by linarith, by simpa [swap, add_assoc, add_comm, add_left_comm] using hx⟩

/-- A containing triangle cannot have a leg shorter than the body's width. -/
theorem width_le_leg₁ (T : RightTriangle) (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (hc : T.Contains K.carrier) :
    w ≤ ‖T.leg₁‖ := by
  let u := ‖T.leg₁‖⁻¹ • T.leg₁
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr T.leg₁_norm_pos)]
    exact inv_mul_cancel₀ (ne_of_gt T.leg₁_norm_pos)
  have hi₁ : inner ℝ T.leg₁ u = ‖T.leg₁‖ := by
    simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt T.leg₁_norm_pos]
  have hi₂ : inner ℝ T.leg₂ u = 0 := by
    have hrev : inner ℝ T.leg₂ T.leg₁ = 0 := (real_inner_comm _ _).trans T.orthogonal
    simp [u, real_inner_smul_right, hrev]
  have hplus : support K.carrier u ≤ inner ℝ T.vertex u + ‖T.leg₁‖ := by
    apply (support_le_iff K _ _).2
    intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hc hx
    simp only [inner_add_left, real_inner_smul_left, hi₁, hi₂, mul_zero, add_zero]
    have hmul := mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) T.leg₁_norm_pos.le
    linarith
  have hminus : support K.carrier (-u) ≤ -inner ℝ T.vertex u := by
    apply (support_le_iff K _ _).2
    intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hc hx
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left, hi₁, hi₂,
      mul_zero, add_zero]
    have hmul := mul_nonneg ha T.leg₁_norm_pos.le
    linarith
  have hwidth := hw u hu
  dsimp [directionalWidth] at hwidth
  linarith

theorem width_le_leg₂ (T : RightTriangle) (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (hc : T.Contains K.carrier) :
    w ≤ ‖T.leg₂‖ := by
  apply T.swap.width_le_leg₁ K hw
  simpa only [Contains, T.swap_carrier] using hc

theorem leg_norms_le_of_area_le (T : RightTriangle) (K : ConvexBody) {w M : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w)
    (hc : T.Contains K.carrier) (harea : T.area ≤ M) :
    ‖T.leg₁‖ ≤ 2 * M / w ∧ ‖T.leg₂‖ ≤ 2 * M / w := by
  have h₁ := T.width_le_leg₁ K hw hc
  have h₂ := T.width_le_leg₂ K hw hc
  rw [T.area_eq_half_leg_product] at harea
  constructor
  · apply (le_div_iff₀ hwpos).2
    have h := mul_le_mul_of_nonneg_left h₂ T.leg₁_norm_pos.le
    nlinarith
  · apply (le_div_iff₀ hwpos).2
    have h := mul_le_mul_of_nonneg_right h₁ T.leg₂_norm_pos.le
    nlinarith

theorem vertex_norm_le (T : RightTriangle) {x : Plane} (hx : x ∈ T.carrier)
    {B : ℝ} (hB : 0 ≤ B) (h₁ : ‖T.leg₁‖ ≤ B) (h₂ : ‖T.leg₂‖ ≤ B) :
    ‖T.vertex‖ ≤ ‖x‖ + 2 * B := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := hx
  have ha₁ : a ≤ 1 := by linarith
  have hb₁ : b ≤ 1 := by linarith
  have hea : T.vertex = x - a • T.leg₁ - b • T.leg₂ := by rw [he]; module
  have hna : ‖a • T.leg₁‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left h₁ ha).trans (by nlinarith)
  have hnb : ‖b • T.leg₂‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_left h₂ hb).trans (by nlinarith)
  rw [hea]
  calc
    ‖x - a • T.leg₁ - b • T.leg₂‖ ≤ ‖x - a • T.leg₁‖ + ‖b • T.leg₂‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖a • T.leg₁‖ + ‖b • T.leg₂‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖x‖ + 2 * B := by linarith

end RightTriangle
end Linderholm
