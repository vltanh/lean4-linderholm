/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SupportExhaustion

/-!
# The exact isosceles enclosure functional of an actual body

For a genuine body of width one, the global oscillation G of its shifted
support functional is attained, and the minimum actual triangle area equals
(beta-G)^2/2. The sharp global bound on this functional is a separate task.

-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm

theorem periodic_abs_maximum {f : ℝ → ℝ} {P : ℝ} (hf : Continuous f)
    (hp : Function.Periodic f P) (hP : 0 < P) :
    ∃ t : ℝ, ∀ u : ℝ, |f u| ≤ |f t| := by
  obtain ⟨t, ht, hm⟩ := (isCompact_Icc : IsCompact (Icc 0 P)).exists_isMaxOn
    (nonempty_Icc.mpr hP.le) hf.abs.continuousOn
  refine ⟨t, ?_⟩
  intro u
  obtain ⟨v, hv, he⟩ := hp.exists_mem_Ico₀ hP u
  rw [he]
  exact hm ⟨hv.1, hv.2.le⟩

def isoscelesLeg (K : ConvexBody) (t : ℝ) : ℝ :=
  SupportModel.leg (angularSupport K) t

def isoscelesOscillation (K : ConvexBody) (t : ℝ) : ℝ :=
  isoscelesLeg K t - SupportModel.legMean

/-- The actual global supremum, over every real orientation. -/
def isoscelesAmplitude (K : ConvexBody) : ℝ :=
  sSup (Set.range (fun t : ℝ => |isoscelesOscillation K t|))

theorem isoscelesOscillation_continuous (K : ConvexBody) :
    Continuous (isoscelesOscillation K) := by
  unfold isoscelesOscillation isoscelesLeg SupportModel.leg
  have h₁ := (angularSupport_continuous K).comp
    (continuous_id.add (continuous_const : Continuous (fun _ : ℝ => Real.pi / 4)))
  have h₂ := (angularSupport_continuous K).comp
    (continuous_id.add (continuous_const : Continuous (fun _ : ℝ => Real.pi)))
  have h₃ := (angularSupport_continuous K).comp
    (continuous_id.add (continuous_const : Continuous (fun _ : ℝ => 3 * Real.pi / 2)))
  exact (((continuous_const.mul h₁).add h₂).add h₃).sub continuous_const

theorem angularSupport_widthOne (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) : SupportModel.WidthOne (angularSupport K) :=
  angularSupport_antipodal K hw

theorem isoscelesOscillation_antipodal (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    isoscelesOscillation K (t + Real.pi) = -isoscelesOscillation K t :=
  SupportModel.legOscillation_antipodal (angularSupport_widthOne K hw) t

theorem isoscelesOscillation_periodic (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    Function.Periodic (isoscelesOscillation K) (2 * Real.pi) := by
  intro t
  rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring,
    isoscelesOscillation_antipodal K hw, isoscelesOscillation_antipodal K hw, neg_neg]

theorem isoscelesAmplitude_spec (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    (∀ t : ℝ, |isoscelesOscillation K t| ≤ isoscelesAmplitude K) ∧
      ∃ t : ℝ, |isoscelesOscillation K t| = isoscelesAmplitude K := by
  obtain ⟨t, ht⟩ := periodic_abs_maximum (isoscelesOscillation_continuous K)
    (isoscelesOscillation_periodic K hw) (by positivity)
  have hb : BddAbove (range (fun u : ℝ => |isoscelesOscillation K u|)) := by
    refine ⟨|isoscelesOscillation K t|, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ht u
  have he : isoscelesAmplitude K = |isoscelesOscillation K t| := by
    apply le_antisymm
    · apply csSup_le (range_nonempty _)
      rintro _ ⟨u, rfl⟩
      exact ht u
    · exact le_csSup hb (mem_range_self t)
  exact ⟨fun u => (ht u).trans_eq he.symm, t, he.symm⟩

theorem isoscelesLeg_eq_sqrt_two_numerator (K : ConvexBody) (t : ℝ) :
    isoscelesLeg K t = Real.sqrt 2 * SupportTriangles.numerator K t (Real.pi / 4) := by
  rw [SupportTriangles.numerator_eq_supportModel]
  unfold isoscelesLeg SupportModel.leg SupportModel.numerator
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  change _ = Real.sqrt 2 * (angularSupport K (t + Real.pi / 4) +
    Real.sqrt 2 / 2 * angularSupport K (t + Real.pi) +
    Real.sqrt 2 / 2 * angularSupport K (t + 3 * Real.pi / 2))
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [congrArg (fun q : ℝ => q * angularSupport K (t + Real.pi)) hs,
    congrArg (fun q : ℝ => q * angularSupport K (t + 3 * Real.pi / 2)) hs]

theorem isoscelesLeg_ge_sqrt_two (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    Real.sqrt 2 ≤ isoscelesLeg K t := by
  have hc : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hs : 0 ≤ Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hH := SupportTriangles.width_le_numerator K hw t (Real.pi / 4) hc hs
  rw [isoscelesLeg_eq_sqrt_two_numerator]
  simpa using mul_le_mul_of_nonneg_left hH (Real.sqrt_nonneg 2)

theorem isoscelesAmplitude_bounds (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    0 ≤ isoscelesAmplitude K ∧
      isoscelesAmplitude K ≤ 1 - 1 / Real.sqrt 2 := by
  obtain ⟨hb, t, ht⟩ := isoscelesAmplitude_spec K hw
  refine ⟨(abs_nonneg _).trans (hb 0), ?_⟩
  obtain ⟨u, hu⟩ := SupportModel.leg_minimum_attained (angularSupport_widthOne K hw) ht
  have hmin := isoscelesLeg_ge_sqrt_two K hw u
  change isoscelesLeg K u = SupportModel.legMean - isoscelesAmplitude K at hu
  rw [hu] at hmin
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hid : 1 - 1 / Real.sqrt 2 = SupportModel.legMean - Real.sqrt 2 := by
    unfold SupportModel.legMean
    field_simp [ne_of_gt hsp]
    nlinarith
  rw [hid]
  linarith

theorem isosceles_minimum_leg_pos (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    0 < SupportModel.legMean - isoscelesAmplitude K := by
  obtain ⟨_, t, ht⟩ := isoscelesAmplitude_spec K hw
  obtain ⟨u, hu⟩ := SupportModel.leg_minimum_attained (angularSupport_widthOne K hw) ht
  have hmin := isoscelesLeg_ge_sqrt_two K hw u
  change isoscelesLeg K u = SupportModel.legMean - isoscelesAmplitude K at hu
  rw [hu] at hmin
  exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).trans_le hmin

theorem isosceles_support_area (K : ConvexBody) (t : ℝ) :
    SupportTriangles.numerator K t (Real.pi / 4) ^ 2 = isoscelesLeg K t ^ 2 / 2 := by
  rw [isoscelesLeg_eq_sqrt_two_numerator, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

def isoscelesMinimumArea (K : ConvexBody) : ℝ :=
  (SupportModel.legMean - isoscelesAmplitude K) ^ 2 / 2

/-- The analytic expression is exactly the attained minimum over all actual
containing isosceles right triangles. -/
theorem exact_isosceles_minimum (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    (∀ T : RightTriangle, T.Isosceles → T.Contains K.carrier →
      isoscelesMinimumArea K ≤ T.area) ∧
      ∃ T : RightTriangle, T.Isosceles ∧ T.Contains K.carrier ∧
        T.area = isoscelesMinimumArea K := by
  obtain ⟨hb, t, ht⟩ := isoscelesAmplitude_spec K hw
  have hpos := isosceles_minimum_leg_pos K hw
  have hlower (u : ℝ) : SupportModel.legMean - isoscelesAmplitude K ≤ isoscelesLeg K u :=
    SupportModel.leg_lower_bound hb u
  constructor
  · apply (SupportExhaustion.isosceles_lower_bound_iff_support_family K
      (by norm_num : (0 : ℝ) < 1) hw).2
    intro u
    rw [isosceles_support_area]
    unfold isoscelesMinimumArea
    have h := hlower u
    nlinarith
  · obtain ⟨u, hu⟩ := SupportModel.leg_minimum_attained (angularSupport_widthOne K hw) ht
    have hc : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hs : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨SupportTriangles.triangle K (by norm_num) hw u (Real.pi / 4) hc hs,
      SupportTriangles.isosceles_of_cos_eq_sin K (by norm_num) hw u (Real.pi / 4) hc hs
        (by rw [Real.cos_pi_div_four, Real.sin_pi_div_four]),
      SupportTriangles.contains K (by norm_num) hw u (Real.pi / 4) hc hs, ?_⟩
    rw [SupportTriangles.triangle_area,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one,
      isosceles_support_area]
    change isoscelesLeg K u = SupportModel.legMean - isoscelesAmplitude K at hu
    rw [hu]
    rfl

theorem isoscelesExtremal_iff_minimum (K : ConvexBody) {c : ℝ}
    (hw : HasConstantWidth K.carrier 1) :
    IsoscelesExtremal K c ↔ c * K.area ≤ isoscelesMinimumArea K := by
  obtain ⟨hlower, T, hi, hc, he⟩ := exact_isosceles_minimum K hw
  constructor
  · intro h
    simpa only [he] using h T hi hc
  · intro h S hiS hcS
    exact h.trans (hlower S hiS hcS)

end Linderholm
