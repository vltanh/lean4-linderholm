/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.IsoscelesMinimum
public import Linderholm.FourierDeficit

/-!
# The two actual comparison families

The amplitude is the attained global supremum over every orientation, and
the reflected amplitude includes both complementary acute angles. The
resulting area expressions are realized by genuine containing triangles.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.AspectComparison

def oscillation (K : ConvexBody) (α t : ℝ) : ℝ :=
  SupportModel.numeratorOscillation (angularSupport K) t α

def amplitude (K : ConvexBody) (α : ℝ) : ℝ :=
  sSup (range (fun t : ℝ => |oscillation K α t|))

def reflectedAmplitude (K : ConvexBody) (α : ℝ) : ℝ :=
  max (amplitude K α) (amplitude K (Real.pi / 2 - α))

theorem oscillation_continuous (K : ConvexBody) (α : ℝ) :
    Continuous (oscillation K α) := by
  unfold oscillation SupportModel.numeratorOscillation SupportModel.numerator
  exact (((angularSupport_continuous K).comp (continuous_id.add continuous_const)).add
    (continuous_const.mul ((angularSupport_continuous K).comp
      (continuous_id.add continuous_const)))).add
    (continuous_const.mul ((angularSupport_continuous K).comp
      (continuous_id.add continuous_const))) |>.sub continuous_const

theorem oscillation_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (α t : ℝ) : oscillation K α (t + Real.pi) = -oscillation K α t :=
  SupportModel.numeratorOscillation_antipodal (angularSupport_widthOne K hw) t α

theorem oscillation_periodic (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (α : ℝ) : Function.Periodic (oscillation K α) (2 * Real.pi) := by
  intro t
  rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring,
    oscillation_antipodal K hw, oscillation_antipodal K hw, neg_neg]

theorem amplitude_spec (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (α : ℝ) :
    (∀ t, |oscillation K α t| ≤ amplitude K α) ∧
      ∃ t, |oscillation K α t| = amplitude K α := by
  obtain ⟨t, ht⟩ := periodic_abs_maximum (oscillation_continuous K α)
    (oscillation_periodic K hw α) (by positivity)
  have hb : BddAbove (range (fun u : ℝ => |oscillation K α u|)) := by
    refine ⟨|oscillation K α t|, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ht u
  have he : amplitude K α = |oscillation K α t| := by
    apply le_antisymm
    · apply csSup_le (range_nonempty _)
      rintro _ ⟨u, rfl⟩
      exact ht u
    · exact le_csSup hb (mem_range_self t)
  exact ⟨fun u => (ht u).trans_eq he.symm, t, he.symm⟩

theorem amplitude_nonneg (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (α : ℝ) :
    0 ≤ amplitude K α := (abs_nonneg _).trans ((amplitude_spec K hw α).1 0)

theorem numerator_minimum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (α : ℝ) :
    ∃ t, SupportTriangles.numerator K t α = SupportModel.numeratorMean α - amplitude K α := by
  obtain ⟨t, ht⟩ := (amplitude_spec K hw α).2
  obtain ⟨u, hu⟩ := SupportModel.numerator_minimum_attained
    (angularSupport_widthOne K hw) ht
  exact ⟨u, by simpa only [SupportTriangles.numerator_eq_supportModel] using hu⟩

theorem numerator_minimum_ge_one (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    1 ≤ SupportModel.numeratorMean α - amplitude K α := by
  obtain ⟨t, ht⟩ := numerator_minimum K hw α
  rw [← ht]
  exact SupportTriangles.width_le_numerator K hw t α
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩).le
    (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])).le

theorem triangle_at_amplitude (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    ∃ T : RightTriangle, T.Contains K.carrier ∧
      T.area = (SupportModel.numeratorMean α - amplitude K α) ^ 2 / Real.sin (2 * α) := by
  obtain ⟨t, ht⟩ := numerator_minimum K hw α
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα.2⟩
  have hs : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  refine ⟨SupportTriangles.triangle K (by norm_num) hw t α hc hs,
    SupportTriangles.contains K (by norm_num) hw t α hc hs, ?_⟩
  rw [SupportTriangles.triangle_area, ht]

theorem mean_complement (α : ℝ) :
    SupportModel.numeratorMean (Real.pi / 2 - α) = SupportModel.numeratorMean α := by
  unfold SupportModel.numeratorMean
  simp only [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

theorem sine_double_complement (α : ℝ) :
    Real.sin (2 * (Real.pi / 2 - α)) = Real.sin (2 * α) := by
  rw [show 2 * (Real.pi / 2 - α) = Real.pi - 2 * α by ring, Real.sin_pi_sub]

theorem complement_acute {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    Real.pi / 2 - α ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith [hα.2], by linarith [hα.1]⟩

theorem reflectedAmplitude_nonneg (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (α : ℝ) : 0 ≤ reflectedAmplitude K α :=
  (amplitude_nonneg K hw α).trans (le_max_left _ _)

theorem reflected_minimum_ge_one (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    1 ≤ SupportModel.numeratorMean α - reflectedAmplitude K α := by
  have h₁ := numerator_minimum_ge_one K hw hα
  have h₂ := numerator_minimum_ge_one K hw (complement_acute hα)
  rw [mean_complement] at h₂
  unfold reflectedAmplitude
  rcases le_total (amplitude K α) (amplitude K (Real.pi / 2 - α)) with h | h
  · rw [max_eq_right h]
    exact h₂
  · rw [max_eq_left h]
    exact h₁

/-- The larger oscillation norm of the two complementary families is
realized by a containing right triangle with the displayed exact area. -/
theorem triangle_at_reflectedAmplitude (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    ∃ T : RightTriangle, T.Contains K.carrier ∧
      T.area = (SupportModel.numeratorMean α - reflectedAmplitude K α) ^ 2 /
        Real.sin (2 * α) := by
  rcases le_total (amplitude K α) (amplitude K (Real.pi / 2 - α)) with h | h
  · obtain ⟨T, hT, he⟩ := triangle_at_amplitude K hw (complement_acute hα)
    refine ⟨T, hT, ?_⟩
    simpa only [reflectedAmplitude, max_eq_right h, mean_complement,
      sine_double_complement] using he
  · obtain ⟨T, hT, he⟩ := triangle_at_amplitude K hw hα
    exact ⟨T, hT, by simpa only [reflectedAmplitude, max_eq_left h] using he⟩

theorem isosceles_comparison (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {c : ℝ} (hcomp : RightExtremal K c) :
    c * K.area ≤ (SupportModel.legMean - isoscelesAmplitude K) ^ 2 / 2 := by
  obtain ⟨_, T, _, hT, he⟩ := exact_isosceles_minimum K hw
  simpa only [he, isoscelesMinimumArea] using hcomp T hT

theorem reflected_comparison (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α c : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) (hcomp : RightExtremal K c) :
    c * K.area ≤ (SupportModel.numeratorMean α - reflectedAmplitude K α) ^ 2 /
      Real.sin (2 * α) := by
  obtain ⟨T, hT, he⟩ := triangle_at_reflectedAmplitude K hw hα
  simpa only [he] using hcomp T hT

theorem reflected_required_deficit (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α c : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) (hc : 0 < c)
    (hcomp : RightExtremal K c) :
    Real.pi / 4 - (SupportModel.numeratorMean α - reflectedAmplitude K α) ^ 2 /
      (c * Real.sin (2 * α)) ≤ areaDeficit K 1 := by
  have hs : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
  have h := (le_div_iff₀ hs).mp (reflected_comparison K hw hα hcomp)
  have harea : K.area ≤ (SupportModel.numeratorMean α - reflectedAmplitude K α) ^ 2 /
      (c * Real.sin (2 * α)) := by
    apply (le_div_iff₀ (mul_pos hc hs)).mpr
    nlinarith
  unfold areaDeficit
  norm_num
  linarith

end Linderholm.AspectComparison
