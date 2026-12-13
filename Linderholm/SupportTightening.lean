/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SupportContinuity
public import Linderholm.TriangleCoordinates

/-!
# Tightening every containing right triangle

All three sides are moved to actual supporting lines of the body.  The result
is an actual containing triangle with the same aspect and no larger area.
This supplies the reduction from arbitrary enclosures to supporting triples.
No assertion about the minimizing orientation or aspect is assumed.

-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm

theorem directionalWidth_smul_nonneg (K : ConvexBody) (u : Plane) {a : ℝ}
    (ha : 0 ≤ a) :
    directionalWidth K.carrier (a • u) = a * directionalWidth K.carrier u := by
  unfold directionalWidth
  rw [← smul_neg, support_smul_nonneg K u ha, support_smul_nonneg K (-u) ha]
  ring

theorem width_all_vectors (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (u : Plane) :
    directionalWidth K.carrier u = w * ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu, directionalWidth, support_zero]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have he : ‖u‖ • (‖u‖⁻¹ • u) = u := by simp [smul_smul, ne_of_gt hn]
  have hnorm : ‖‖u‖⁻¹ • u‖ = 1 := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), ne_of_gt hn]
  calc
    directionalWidth K.carrier u = directionalWidth K.carrier (‖u‖ • (‖u‖⁻¹ • u)) := by rw [he]
    _ = ‖u‖ * directionalWidth K.carrier (‖u‖⁻¹ • u) :=
      directionalWidth_smul_nonneg K _ (norm_nonneg _)
    _ = w * ‖u‖ := by rw [hw _ hnorm]; ring

namespace RightTriangle

def dualLeg₁ (T : RightTriangle) : Plane := (‖T.leg₁‖ ^ 2)⁻¹ • T.leg₁
def dualLeg₂ (T : RightTriangle) : Plane := (‖T.leg₂‖ ^ 2)⁻¹ • T.leg₂

@[simp] theorem inner_leg₁_dualLeg₁ (T : RightTriangle) :
    inner ℝ T.leg₁ T.dualLeg₁ = 1 := by
  simp [dualLeg₁, inner_smul_right, real_inner_self_eq_norm_sq,
    ne_of_gt T.leg₁_norm_pos]

@[simp] theorem inner_leg₂_dualLeg₂ (T : RightTriangle) :
    inner ℝ T.leg₂ T.dualLeg₂ = 1 := by
  simp [dualLeg₂, inner_smul_right, real_inner_self_eq_norm_sq,
    ne_of_gt T.leg₂_norm_pos]

@[simp] theorem inner_leg₁_dualLeg₂ (T : RightTriangle) :
    inner ℝ T.leg₁ T.dualLeg₂ = 0 := by
  simp [dualLeg₂, inner_smul_right, T.orthogonal]

@[simp] theorem inner_leg₂_dualLeg₁ (T : RightTriangle) :
    inner ℝ T.leg₂ T.dualLeg₁ = 0 := by
  have h : inner ℝ T.leg₂ T.leg₁ = 0 := (real_inner_comm _ _).trans T.orthogonal
  simp [dualLeg₁, inner_smul_right, h]

theorem dual_frame_reconstruct (T : RightTriangle) (x : Plane) :
    x = inner ℝ x T.dualLeg₁ • T.leg₁ + inner ℝ x T.dualLeg₂ • T.leg₂ := by
  simpa only [dualLeg₁, dualLeg₂, inner_smul_right, div_eq_mul_inv, mul_comm]
    using T.frame_reconstruct x

theorem mem_carrier_iff_dual (T : RightTriangle) (x : Plane) :
    x ∈ T.carrier ↔
      0 ≤ inner ℝ (x - T.vertex) T.dualLeg₁ ∧
      0 ≤ inner ℝ (x - T.vertex) T.dualLeg₂ ∧
      inner ℝ (x - T.vertex) (T.dualLeg₁ + T.dualLeg₂) ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simpa only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
      inner_leg₁_dualLeg₁, inner_leg₂_dualLeg₂, inner_leg₁_dualLeg₂,
      inner_leg₂_dualLeg₁, mul_one, mul_zero, add_zero, zero_add,
      add_sub_cancel_left, add_sub_cancel_right] using ⟨ha, hb, hab⟩
  · rintro ⟨ha, hb, hab⟩
    refine ⟨inner ℝ (x - T.vertex) T.dualLeg₁,
      inner ℝ (x - T.vertex) T.dualLeg₂, ha, hb, ?_, ?_⟩
    · simpa only [inner_add_right] using hab
    · have he := congrArg (fun y : Plane => T.vertex + y)
        (T.dual_frame_reconstruct (x - T.vertex))
      simpa only [add_sub_cancel, add_sub_cancel_left, add_assoc] using he

theorem dual_sum_ne_zero (T : RightTriangle) : T.dualLeg₁ + T.dualLeg₂ ≠ 0 := by
  intro h
  have hi := congrArg (fun u : Plane => inner ℝ T.leg₁ u) h
  simpa [inner_add_right] using hi

end RightTriangle

namespace SupportTightening

def firstOffset (K : ConvexBody) (T : RightTriangle) : ℝ := support K.carrier (-T.dualLeg₁)
def secondOffset (K : ConvexBody) (T : RightTriangle) : ℝ := support K.carrier (-T.dualLeg₂)
def factor (K : ConvexBody) (T : RightTriangle) : ℝ :=
  support K.carrier (T.dualLeg₁ + T.dualLeg₂) + firstOffset K T + secondOffset K T

theorem factor_pos (K : ConvexBody) (T : RightTriangle) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w) : 0 < factor K T := by
  have hsum := support_subadditive K (-T.dualLeg₁) (-T.dualLeg₂)
  have hwidth := width_all_vectors K hw (T.dualLeg₁ + T.dualLeg₂)
  have hn : 0 < ‖T.dualLeg₁ + T.dualLeg₂‖ := norm_pos_iff.mpr T.dual_sum_ne_zero
  have hp := mul_pos hwpos hn
  simp only [← neg_add, directionalWidth] at hsum hwidth
  dsimp [factor, firstOffset, secondOffset]
  linarith

theorem offsets_le (K : ConvexBody) (T : RightTriangle) (hc : T.Contains K.carrier) :
    firstOffset K T ≤ -inner ℝ T.vertex T.dualLeg₁ ∧
    secondOffset K T ≤ -inner ℝ T.vertex T.dualLeg₂ ∧
    support K.carrier (T.dualLeg₁ + T.dualLeg₂) ≤
      inner ℝ T.vertex (T.dualLeg₁ + T.dualLeg₂) + 1 := by
  refine ⟨(support_le_iff K _ _).2 ?_, (support_le_iff K _ _).2 ?_,
    (support_le_iff K _ _).2 ?_⟩
  · intro x hx
    have h := ((T.mem_carrier_iff_dual x).1 (hc hx)).1
    simp only [inner_sub_left, inner_neg_right] at h ⊢
    linarith
  · intro x hx
    have h := ((T.mem_carrier_iff_dual x).1 (hc hx)).2.1
    simp only [inner_sub_left, inner_neg_right] at h ⊢
    linarith
  · intro x hx
    have h := ((T.mem_carrier_iff_dual x).1 (hc hx)).2.2
    simp only [inner_sub_left] at h
    linarith

theorem factor_le_one (K : ConvexBody) (T : RightTriangle)
    (hc : T.Contains K.carrier) : factor K T ≤ 1 := by
  obtain ⟨ha, hb, hn⟩ := offsets_le K T hc
  rw [inner_add_right] at hn
  dsimp [factor]
  linarith

def triangle (K : ConvexBody) (T : RightTriangle) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w) : RightTriangle where
  vertex := -(firstOffset K T) • T.leg₁ + -(secondOffset K T) • T.leg₂
  leg₁ := factor K T • T.leg₁
  leg₂ := factor K T • T.leg₂
  leg₁_ne_zero := smul_ne_zero (ne_of_gt (factor_pos K T hwpos hw)) T.leg₁_ne_zero
  leg₂_ne_zero := smul_ne_zero (ne_of_gt (factor_pos K T hwpos hw)) T.leg₂_ne_zero
  orthogonal := by simp [real_inner_smul_left, inner_smul_right, T.orthogonal]

theorem contains (K : ConvexBody) (T : RightTriangle) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w) :
    (triangle K T hwpos hw).Contains K.carrier := by
  intro x hx
  let a := inner ℝ x T.dualLeg₁ + firstOffset K T
  let b := inner ℝ x T.dualLeg₂ + secondOffset K T
  have hF := factor_pos K T hwpos hw
  have ha : 0 ≤ a := by
    have h := inner_le_support K (-T.dualLeg₁) x hx
    simp only [inner_neg_right] at h
    dsimp [a, firstOffset]
    linarith
  have hb : 0 ≤ b := by
    have h := inner_le_support K (-T.dualLeg₂) x hx
    simp only [inner_neg_right] at h
    dsimp [b, secondOffset]
    linarith
  have hab : a + b ≤ factor K T := by
    have h := inner_le_support K (T.dualLeg₁ + T.dualLeg₂) x hx
    rw [inner_add_right] at h
    dsimp [a, b, factor]
    linarith
  refine ⟨a / factor K T, b / factor K T,
    div_nonneg ha hF.le, div_nonneg hb hF.le, ?_, ?_⟩
  · rw [← add_div]
    exact (div_le_iff₀ hF).2 (by simpa using hab)
  · have h₁ : a / factor K T * factor K T = a := div_mul_cancel₀ _ hF.ne'
    have h₂ : b / factor K T * factor K T = b := div_mul_cancel₀ _ hF.ne'
    change x = (-(firstOffset K T) • T.leg₁ + -(secondOffset K T) • T.leg₂) +
      (a / factor K T) • (factor K T • T.leg₁) +
      (b / factor K T) • (factor K T • T.leg₂)
    rw [smul_smul, smul_smul, h₁, h₂]
    calc
      x = inner ℝ x T.dualLeg₁ • T.leg₁ +
          inner ℝ x T.dualLeg₂ • T.leg₂ := T.dual_frame_reconstruct x
      _ = _ := by dsimp [a, b]; module

theorem area (K : ConvexBody) (T : RightTriangle) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w) :
    (triangle K T hwpos hw).area = factor K T ^ 2 * T.area := by
  rw [RightTriangle.area_eq_half_leg_product, T.area_eq_half_leg_product]
  simp only [triangle, norm_smul, Real.norm_eq_abs,
    abs_of_pos (factor_pos K T hwpos hw)]
  ring

theorem area_le (K : ConvexBody) (T : RightTriangle) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w)
    (hc : T.Contains K.carrier) : (triangle K T hwpos hw).area ≤ T.area := by
  rw [area]
  have hp := factor_pos K T hwpos hw
  have hle := factor_le_one K T hc
  have hsq : factor K T ^ 2 ≤ 1 := by nlinarith
  simpa using mul_le_mul_of_nonneg_right hsq T.area_nonneg

theorem isosceles (K : ConvexBody) (T : RightTriangle) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w) (hi : T.Isosceles) :
    (triangle K T hwpos hw).Isosceles := by
  change ‖factor K T • T.leg₁‖ = ‖factor K T • T.leg₂‖
  rw [norm_smul, norm_smul, hi]

/-- Tightening shrinks the actual filled triangle. -/
theorem subset_original (K : ConvexBody) (T : RightTriangle) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w)
    (hc : T.Contains K.carrier) :
    (triangle K T hwpos hw).carrier ⊆ T.carrier := by
  intro x hx
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  obtain ⟨hA, hB, hN⟩ := offsets_le K T hc
  have hp := (factor_pos K T hwpos hw).le
  apply (T.mem_carrier_iff_dual _).2
  simp only [triangle, inner_sub_left, inner_add_left, inner_add_right,
    real_inner_smul_left, T.inner_leg₁_dualLeg₁, T.inner_leg₁_dualLeg₂,
    T.inner_leg₂_dualLeg₁, T.inner_leg₂_dualLeg₂, mul_zero, mul_one,
    zero_add, add_zero]
  have hprod := mul_le_mul_of_nonneg_right hab hp
  have hapos := mul_nonneg ha hp
  have hbpos := mul_nonneg hb hp
  rw [inner_add_right] at hN
  dsimp [factor] at hprod
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  dsimp only [factor]
  nlinarith

end SupportTightening
end Linderholm
