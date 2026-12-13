/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Excluding harmonic contact cells, including their endpoints

The global enclosure numerator is continuously differentiable even when its
support formula changes cell. Within a closed cell it is C+A cos t+B sin t.
If its value exceeds C, a stationary point is the maximum branch of that
sinusoid. This lemma excludes that entire cell from global minima, including
boundary contacts. No second derivative across a contact switch is assumed.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.HarmonicCell

def value (C A B t : ℝ) : ℝ := C + A * Real.cos t + B * Real.sin t

theorem hasDerivAt_value (C A B t : ℝ) :
    HasDerivAt (value C A B) (-A * Real.sin t + B * Real.cos t) t := by
  convert (((Real.hasDerivAt_cos t).const_mul A).const_add C).add
    ((Real.hasDerivAt_sin t).const_mul B) using 1 <;> simp [value] <;> ring

theorem stationary_difference (C A B x y : ℝ)
    (hx : -A * Real.sin x + B * Real.cos x = 0) :
    value C A B y - value C A B x =
      (value C A B x - C) * (Real.cos (y - x) - 1) := by
  have hadd : y = x + (y - x) := by ring
  rw [show value C A B y = value C A B (x + (y - x)) by rw [hadd.symm]]
  dsimp [value]
  rw [Real.cos_add, Real.sin_add]
  linear_combination Real.sin (y - x) * hx

theorem not_global_minimum {f : ℝ → ℝ} {u v x C A B : ℝ}
    (huv : u < v) (hlength : v - u < 2 * Real.pi) (hx : x ∈ Icc u v)
    (hf : DifferentiableAt ℝ f x)
    (hcell : EqOn f (value C A B) (Icc u v)) (hvalue : C < f x) :
    ¬ (∀ y : ℝ, f x ≤ f y) := by
  intro hmin
  have hlocal : IsLocalMin f x := Filter.Eventually.of_forall hmin
  have hzero : HasDerivAt f 0 x := by
    simpa only [hlocal.deriv_eq_zero] using hf.hasDerivAt
  have hwithin : HasDerivWithinAt f (-A * Real.sin x + B * Real.cos x)
      (Icc u v) x :=
    (hasDerivAt_value C A B x).hasDerivWithinAt.congr_of_mem hcell hx
  have huniq : UniqueDiffWithinAt ℝ (Icc u v) x := uniqueDiffOn_Icc huv x hx
  have hstationary : -A * Real.sin x + B * Real.cos x = 0 :=
    (hwithin.derivWithin huniq).symm.trans (hzero.hasDerivWithinAt.derivWithin huniq)
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ Icc u v, y ≠ x := by
    by_cases hu : u = x
    · exact ⟨v, ⟨le_of_lt huv, le_rfl⟩, by rw [← hu]; exact ne_of_gt huv⟩
    · exact ⟨u, ⟨le_rfl, le_of_lt huv⟩, hu⟩
  have hdiff0 : y - x ≠ 0 := sub_ne_zero.mpr hyx
  have hdiffLo : -(2 * Real.pi) < y - x := by linarith [hx.2, hy.1]
  have hdiffHi : y - x < 2 * Real.pi := by linarith [hx.1, hy.2]
  have hcos : Real.cos (y - x) < 1 := by
    have hle := Real.cos_le_one (y - x)
    have hne : Real.cos (y - x) ≠ 1 := fun he =>
      hdiff0 ((Real.cos_eq_one_iff_of_lt_of_lt hdiffLo hdiffHi).mp he)
    exact lt_of_le_of_ne hle hne
  have hidentity := stationary_difference C A B x y hstationary
  rw [← hcell hx, ← hcell hy] at hidentity
  have hnegative : (f x - C) * (Real.cos (y - x) - 1) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hvalue) (sub_neg.mpr hcos)
  linarith [hmin y]

theorem not_global_minimum_of_constant_le_one {f : ℝ → ℝ} {u v x C A B : ℝ}
    (huv : u < v) (hlength : v - u < 2 * Real.pi) (hx : x ∈ Icc u v)
    (hf : DifferentiableAt ℝ f x)
    (hcell : EqOn f (value C A B) (Icc u v))
    (hC : C ≤ 1) (hvalue : 1 < f x) : ¬ (∀ y : ℝ, f x ≤ f y) :=
  not_global_minimum huv hlength hx hf hcell (lt_of_le_of_lt hC hvalue)

end Linderholm.HarmonicCell
