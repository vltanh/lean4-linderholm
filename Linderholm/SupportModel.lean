module

public import Mathlib

@[expose] public section

/-!
# Algebra of the two support-function triangle families

These lemmas keep the width-one hypothesis explicit. The separate geometric
bridge must prove that a body's support function has this property and that
the displayed numerators give areas of actual containing triangles.
No such geometric assertion is an axiom here.

Uncompiled draft; no build or compiler has been run.
-/

namespace Linderholm.SupportModel

/-- The antipodal support identity after normalization to width one. -/
def WidthOne (h : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, h t + h (t + Real.pi) = 1

/-- Numerator of the supporting right triangle at orientation t and aspect a. -/
noncomputable def numerator (h : ℝ → ℝ) (t a : ℝ) : ℝ :=
  h (t + a) + Real.cos a * h (t + Real.pi) +
    Real.sin a * h (t + 3 * Real.pi / 2)

/-- Numerator's antipodal mean; no optimization is involved. -/
noncomputable def numeratorMean (a : ℝ) : ℝ :=
  (1 + Real.cos a + Real.sin a) / 2

/-- Correctly shifted isosceles leg functional. -/
noncomputable def leg (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * h (t + Real.pi / 4) + h (t + Real.pi) +
    h (t + 3 * Real.pi / 2)

noncomputable def legMean : ℝ :=
  1 + Real.sqrt 2 / 2

noncomputable def legOscillation (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  leg h t - legMean

noncomputable def numeratorOscillation (h : ℝ → ℝ) (t a : ℝ) : ℝ :=
  numerator h t a - numeratorMean a

/-- Moving a support argument by pi replaces its value by its complement. -/
theorem shifted_support {h : ℝ → ℝ} (hw : WidthOne h) (t s : ℝ) :
    h (t + Real.pi + s) = 1 - h (t + s) := by
  have hh := hw (t + s)
  have heq : t + Real.pi + s = (t + s) + Real.pi := by ring
  rw [heq]
  linarith

/-- Antipodal orientations have a fixed sum of triangle numerators. -/
theorem numerator_antipodal {h : ℝ → ℝ} (hw : WidthOne h)
    (t a : ℝ) :
    numerator h (t + Real.pi) a + numerator h t a =
      2 * numeratorMean a := by
  unfold numerator numeratorMean
  rw [shifted_support hw t a, shifted_support hw t Real.pi,
    shifted_support hw t (3 * Real.pi / 2)]
  ring

theorem numeratorOscillation_antipodal {h : ℝ → ℝ}
    (hw : WidthOne h) (t a : ℝ) :
    numeratorOscillation h (t + Real.pi) a =
      -numeratorOscillation h t a := by
  have hh := numerator_antipodal hw t a
  unfold numeratorOscillation
  linarith

/-- The isosceles support functional has the required constant antipodal sum. -/
theorem leg_antipodal {h : ℝ → ℝ} (hw : WidthOne h) (t : ℝ) :
    leg h (t + Real.pi) + leg h t = 2 * legMean := by
  unfold leg legMean
  rw [shifted_support hw t (Real.pi / 4), shifted_support hw t Real.pi,
    shifted_support hw t (3 * Real.pi / 2)]
  ring

theorem legOscillation_antipodal {h : ℝ → ℝ}
    (hw : WidthOne h) (t : ℝ) :
    legOscillation h (t + Real.pi) = -legOscillation h t := by
  have hh := leg_antipodal hw t
  unfold legOscillation
  linarith

/-- One member of every antipodal pair is no larger than the mean. -/
theorem one_of_pair_le_mean {h : ℝ → ℝ} (hw : WidthOne h)
    (t a : ℝ) :
    numerator h t a ≤ numeratorMean a ∨
      numerator h (t + Real.pi) a ≤ numeratorMean a := by
  have hh := numerator_antipodal hw t a
  by_cases ht : numerator h t a ≤ numeratorMean a
  · exact Or.inl ht
  · right
    linarith

/-- If an absolute oscillation maximum is attained, the negative maximum is
also attained, by the exact antipodal identity. -/
theorem leg_minimum_attained {h : ℝ → ℝ} (hw : WidthOne h)
    {G t : ℝ} (hpeak : |legOscillation h t| = G) :
    ∃ u : ℝ, leg h u = legMean - G := by
  by_cases ht : legOscillation h t ≤ 0
  · refine ⟨t, ?_⟩
    rw [abs_of_nonpos ht] at hpeak
    unfold legOscillation at hpeak
    linarith
  · refine ⟨t + Real.pi, ?_⟩
    have hp : 0 ≤ legOscillation h t := le_of_lt (lt_of_not_ge ht)
    rw [abs_of_nonneg hp] at hpeak
    have hh := legOscillation_antipodal hw t
    unfold legOscillation at hh hpeak
    linarith

/-- A supremum bound gives the matching lower bound at every orientation. -/
theorem leg_lower_bound {h : ℝ → ℝ} {G : ℝ}
    (hbound : ∀ t : ℝ, |legOscillation h t| ≤ G) (t : ℝ) :
    legMean - G ≤ leg h t := by
  have hh := (abs_le.mp (hbound t)).1
  unfold legOscillation at hh
  linarith

/-- The least leg is exactly mean minus oscillation, with attainment explicit. -/
theorem exact_leg_minimum {h : ℝ → ℝ} (hw : WidthOne h) {G : ℝ}
    (hbound : ∀ t : ℝ, |legOscillation h t| ≤ G)
    (hpeak : ∃ t : ℝ, |legOscillation h t| = G) :
    (∀ t : ℝ, legMean - G ≤ leg h t) ∧
      ∃ t : ℝ, leg h t = legMean - G := by
  constructor
  · exact leg_lower_bound hbound
  · obtain ⟨t, ht⟩ := hpeak
    exact leg_minimum_attained hw ht

/-- The same argument applies to every fixed acute angle. -/
theorem numerator_minimum_attained {h : ℝ → ℝ} (hw : WidthOne h)
    {M t a : ℝ} (hpeak : |numeratorOscillation h t a| = M) :
    ∃ u : ℝ, numerator h u a = numeratorMean a - M := by
  by_cases ht : numeratorOscillation h t a ≤ 0
  · refine ⟨t, ?_⟩
    rw [abs_of_nonpos ht] at hpeak
    unfold numeratorOscillation at hpeak
    linarith
  · refine ⟨t + Real.pi, ?_⟩
    have hp : 0 ≤ numeratorOscillation h t a :=
      le_of_lt (lt_of_not_ge ht)
    rw [abs_of_nonneg hp] at hpeak
    have hh := numeratorOscillation_antipodal hw t a
    unfold numeratorOscillation at hh hpeak
    linarith

/-- Rewriting a ratio comparison as a required area deficit.
Positivity is explicit, so no sign is lost when multiplying denominators. -/
theorem required_deficit_of_competitor
    {delta diskArea numeratorValue angleFactor C : ℝ}
    (hC : 0 < C) (hS : 0 < angleFactor)
    (hA : 0 < diskArea - delta)
    (hcompetitor :
      C ≤ numeratorValue ^ 2 / (angleFactor * (diskArea - delta))) :
    diskArea - numeratorValue ^ 2 / (C * angleFactor) ≤ delta := by
  have hden : 0 < angleFactor * (diskArea - delta) := mul_pos hS hA
  have hmul : C * (angleFactor * (diskArea - delta)) ≤ numeratorValue ^ 2 :=
    (le_div_iff₀ hden).mp hcompetitor
  have hpos : 0 < C * angleFactor := mul_pos hC hS
  have hdiv : diskArea - delta ≤ numeratorValue ^ 2 / (C * angleFactor) := by
    apply (le_div_iff₀ hpos).2
    nlinarith [hmul]
  linarith

end Linderholm.SupportModel
