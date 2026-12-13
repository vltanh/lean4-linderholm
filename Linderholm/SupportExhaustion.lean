/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SupportContinuity
public import Linderholm.TriangleCoordinates

/-!
# The angular support family covers every possible optimum

The two legs of an arbitrary right triangle can be ordered to give a positive
orthonormal frame.  Balancing the hypotenuse angle against the leg lengths
then gives a member of SupportTriangles with no larger area.  The isosceles
case uses exactly pi/4.  Consequently lower bounds on the support family
are lower bounds for every enclosing triangle, with no orientation or aspect
exception.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm
namespace SupportExhaustion

open SupportTriangles

theorem tangent_sub_pi_div_two (t : ℝ) :
    tangent (t - Real.pi / 2) = normal t := by
  ext i
  fin_cases i <;> simp [tangent, normal, Real.cos_sub, Real.sin_sub]

theorem normal_sub_pi_div_two (t : ℝ) :
    normal (t - Real.pi / 2) = -tangent t := by
  ext i
  fin_cases i <;> simp [tangent, normal, Real.cos_sub, Real.sin_sub]

/-- Swapping the names of the legs, if necessary, produces the positively
oriented angular frame. The filled triangle and its area are unchanged. -/
theorem oriented_frame (T : RightTriangle) :
    ∃ S : RightTriangle, ∃ t : ℝ,
      S.carrier = T.carrier ∧ S.area = T.area ∧
      (S.Isosceles ↔ T.Isosceles) ∧
      S.leg₁ = ‖S.leg₁‖ • normal t ∧
      S.leg₂ = ‖S.leg₂‖ • tangent t := by
  let e := ‖T.leg₁‖⁻¹ • T.leg₁
  let f := ‖T.leg₂‖⁻¹ • T.leg₂
  have heunit : ‖e‖ = 1 := by
    simp [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr T.leg₁_norm_pos),
      ne_of_gt T.leg₁_norm_pos]
  have hfunit : ‖f‖ = 1 := by
    simp [f, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr T.leg₂_norm_pos),
      ne_of_gt T.leg₂_norm_pos]
  obtain ⟨t, ht⟩ := exists_normal_eq heunit
  have horth : inner ℝ f (normal t) = 0 := by
    have h : inner ℝ T.leg₂ T.leg₁ = 0 := (real_inner_comm _ _).trans T.orthogonal
    rw [ht]
    simp [e, f, real_inner_smul_left, real_inner_smul_right, h]
  have hf : f = inner ℝ f (tangent t) • tangent t := by
    simpa only [horth, zero_smul, zero_add] using frame_reconstruct t f
  have habs : |inner ℝ f (tangent t)| = 1 := by
    have hn := congrArg norm hf
    simpa only [hfunit, norm_smul, tangent_norm, Real.norm_eq_abs, mul_one] using hn.symm
  have he : T.leg₁ = ‖T.leg₁‖ • normal t := by
    rw [ht]
    simp [e, smul_smul, ne_of_gt T.leg₁_norm_pos]
  have hfl : T.leg₂ = ‖T.leg₂‖ • f := by
    simp [f, smul_smul, ne_of_gt T.leg₂_norm_pos]
  rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp habs with hk | hk
  · refine ⟨T, t, rfl, rfl, Iff.rfl, he, ?_⟩
    conv_lhs => rw [hfl, hf, hk, one_smul]
  · have hfneg : f = -tangent t := by simpa only [hk, neg_one_smul] using hf
    refine ⟨T.swap, t - Real.pi / 2, T.swap_carrier, ?_, ?_, ?_, ?_⟩
    · unfold RightTriangle.area
      rw [T.swap_carrier]
    · change (‖T.leg₂‖ = ‖T.leg₁‖) ↔ (‖T.leg₁‖ = ‖T.leg₂‖)
      exact eq_comm
    · change T.leg₂ = ‖T.leg₂‖ • normal (t - Real.pi / 2)
      rw [normal_sub_pi_div_two]
      conv_lhs => rw [hfl, hfneg]
    · change T.leg₁ = ‖T.leg₁‖ • tangent (t - Real.pi / 2)
      rw [tangent_sub_pi_div_two]
      exact he

theorem numerator_le_balanced (K : ConvexBody) (T : RightTriangle)
    (hcontains : T.Contains K.carrier) (t a : ℝ)
    (hc : 0 < Real.cos a) (hs : 0 < Real.sin a)
    (h₁ : T.leg₁ = ‖T.leg₁‖ • normal t)
    (h₂ : T.leg₂ = ‖T.leg₂‖ • tangent t)
    (hbalance : Real.cos a * ‖T.leg₁‖ = Real.sin a * ‖T.leg₂‖) :
    numerator K t a ≤ Real.cos a * ‖T.leg₁‖ := by
  have hn₁ : inner ℝ T.leg₁ (normal t) = ‖T.leg₁‖ := by
    conv_lhs => rw [h₁]
    simp [real_inner_smul_left, normal_norm]
  have hn₂ : inner ℝ T.leg₂ (normal t) = 0 := by
    rw [h₂]
    simp [real_inner_smul_left, tangent_inner_normal]
  have ht₁ : inner ℝ T.leg₁ (tangent t) = 0 := by
    rw [h₁]
    simp [real_inner_smul_left, normal_inner_tangent]
  have ht₂ : inner ℝ T.leg₂ (tangent t) = ‖T.leg₂‖ := by
    conv_lhs => rw [h₂]
    simp [real_inner_smul_left, tangent_norm]
  have hfirst : support K.carrier (-normal t) ≤ -inner ℝ T.vertex (normal t) := by
    apply (support_le_iff K _ _).2
    intro x hx
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hcontains hx
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left, hn₁, hn₂,
      mul_zero, add_zero]
    have h := mul_nonneg hp T.leg₁_norm_pos.le
    linarith
  have hsecond : support K.carrier (-tangent t) ≤ -inner ℝ T.vertex (tangent t) := by
    apply (support_le_iff K _ _).2
    intro x hx
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hcontains hx
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left, ht₁, ht₂,
      mul_zero, add_zero, zero_add]
    have h := mul_nonneg hq T.leg₂_norm_pos.le
    linarith
  have hhyp : support K.carrier (normal (t + a)) ≤
      inner ℝ T.vertex (normal (t + a)) + Real.cos a * ‖T.leg₁‖ := by
    apply (support_le_iff K _ _).2
    intro x hx
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hcontains hx
    rw [inner_normal_add, inner_normal_add]
    simp only [inner_add_left, real_inner_smul_left, hn₁, hn₂, ht₁, ht₂,
      mul_zero, mul_one, zero_add, add_zero]
    have h := mul_le_mul_of_nonneg_left hpq (mul_pos hc T.leg₁_norm_pos).le
    have hbq := congrArg (fun y : ℝ => q * y) hbalance
    nlinarith
  have hc' := mul_le_mul_of_nonneg_left hfirst hc.le
  have hs' := mul_le_mul_of_nonneg_left hsecond hs.le
  rw [inner_normal_add] at hhyp
  unfold numerator
  linarith

theorem supporting_area_le_balanced (K : ConvexBody) (T : RightTriangle)
    {w : ℝ} (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w)
    (hcontains : T.Contains K.carrier) (t a : ℝ)
    (hc : 0 < Real.cos a) (hs : 0 < Real.sin a)
    (h₁ : T.leg₁ = ‖T.leg₁‖ • normal t)
    (h₂ : T.leg₂ = ‖T.leg₂‖ • tangent t)
    (hbalance : Real.cos a * ‖T.leg₁‖ = Real.sin a * ‖T.leg₂‖) :
    numerator K t a ^ 2 / Real.sin (2 * a) ≤ T.area := by
  have hH := numerator_le_balanced K T hcontains t a hc hs h₁ h₂ hbalance
  have hp := numerator_pos K hwpos hw t a hc.le hs.le
  have hsquare : numerator K t a ^ 2 ≤ (Real.cos a * ‖T.leg₁‖) ^ 2 := by
    nlinarith
  have hden : 0 < Real.sin (2 * a) := by rw [Real.sin_two_mul]; positivity
  apply (div_le_iff₀ hden).2
  calc
    numerator K t a ^ 2 ≤ (Real.cos a * ‖T.leg₁‖) ^ 2 := hsquare
    _ = (Real.cos a * ‖T.leg₁‖) * (Real.sin a * ‖T.leg₂‖) := by
      rw [← hbalance, pow_two]
    _ = T.area * Real.sin (2 * a) := by
      rw [T.area_eq_half_leg_product, Real.sin_two_mul]
      ring

/-- Every containing right triangle is dominated by the actual angular
support family at some acute aspect. -/
theorem support_family_cofinal (K : ConvexBody) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w)
    (T : RightTriangle) (hT : T.Contains K.carrier) :
    ∃ t a : ℝ, a ∈ Ioo 0 (Real.pi / 2) ∧
      numerator K t a ^ 2 / Real.sin (2 * a) ≤ T.area := by
  obtain ⟨S, t, hcarrier, harea, hiso, h₁, h₂⟩ := oriented_frame T
  have hcS : S.Contains K.carrier := by simpa only [RightTriangle.Contains, hcarrier] using hT
  let z := ‖S.leg₁‖ / ‖S.leg₂‖
  let a := Real.arctan z
  have hz : 0 < z := div_pos S.leg₁_norm_pos S.leg₂_norm_pos
  have ha : a ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr hz, Real.arctan_lt_pi_div_two z⟩
  have hc : 0 < Real.cos a := Real.cos_arctan_pos z
  have hs : 0 < Real.sin a := Real.sin_arctan_pos.mpr hz
  have hbalance : Real.cos a * ‖S.leg₁‖ = Real.sin a * ‖S.leg₂‖ := by
    dsimp [a]
    rw [Real.sin_arctan, Real.cos_arctan]
    dsimp [z]
    field_simp [ne_of_gt S.leg₂_norm_pos]
    <;> ring
  refine ⟨t, a, ha, ?_⟩
  rw [← harea]
  exact supporting_area_le_balanced K S hwpos hw hcS t a hc hs h₁ h₂ hbalance

theorem isosceles_family_cofinal (K : ConvexBody) {w : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w)
    (T : RightTriangle) (hiso : T.Isosceles) (hT : T.Contains K.carrier) :
    ∃ t : ℝ, numerator K t (Real.pi / 4) ^ 2 ≤ T.area := by
  obtain ⟨S, t, hcarrier, harea, hi, h₁, h₂⟩ := oriented_frame T
  have hcS : S.Contains K.carrier := by simpa only [RightTriangle.Contains, hcarrier] using hT
  have hisoS : S.Isosceles := hi.mpr hiso
  have hc : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hbalance : Real.cos (Real.pi / 4) * ‖S.leg₁‖ =
      Real.sin (Real.pi / 4) * ‖S.leg₂‖ := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, hisoS]
  refine ⟨t, ?_⟩
  have h := supporting_area_le_balanced K S hwpos hw hcS t (Real.pi / 4)
    hc hs h₁ h₂ hbalance
  simpa [harea, show 2 * (Real.pi / 4) = Real.pi / 2 by ring] using h

/-- Checking the supporting family suffices for a lower bound over every
right triangle. This is an equivalence about actual geometric containment. -/
theorem lower_bound_iff_support_family (K : ConvexBody) {w c : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w) :
    (∀ T : RightTriangle, T.Contains K.carrier → c ≤ T.area) ↔
      ∀ t a : ℝ, a ∈ Ioo 0 (Real.pi / 2) →
        c ≤ numerator K t a ^ 2 / Real.sin (2 * a) := by
  constructor
  · intro h t a ha
    have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
    have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1
      (by linarith [ha.2, Real.pi_pos])
    have ht := h (triangle K hwpos hw t a hc hs) (contains K hwpos hw t a hc hs)
    simpa only [triangle_area] using ht
  · intro h T hT
    obtain ⟨t, a, ha, hle⟩ := support_family_cofinal K hwpos hw T hT
    exact (h t a ha).trans hle

theorem isosceles_lower_bound_iff_support_family (K : ConvexBody) {w c : ℝ}
    (hwpos : 0 < w) (hw : HasConstantWidth K.carrier w) :
    (∀ T : RightTriangle, T.Isosceles → T.Contains K.carrier → c ≤ T.area) ↔
      ∀ t : ℝ, c ≤ numerator K t (Real.pi / 4) ^ 2 := by
  constructor
  · intro h t
    have hc : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hs : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hi := isosceles_of_cos_eq_sin K hwpos hw t (Real.pi / 4) hc hs
      (by rw [Real.cos_pi_div_four, Real.sin_pi_div_four])
    have ht := h (triangle K hwpos hw t (Real.pi / 4) hc hs) hi
      (contains K hwpos hw t (Real.pi / 4) hc hs)
    simpa [triangle_area, show 2 * (Real.pi / 4) = Real.pi / 2 by ring] using ht
  · intro h T hiso hT
    obtain ⟨t, ht⟩ := isosceles_family_cofinal K hwpos hw T hiso hT
    exact (h t).trans ht

end SupportExhaustion
end Linderholm
