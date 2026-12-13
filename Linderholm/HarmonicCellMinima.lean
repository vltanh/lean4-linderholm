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

/-- On a region where the harmonic part is nonnegative, its second
derivative is nonpositive. In particular this includes C=-1/2 and q>-1/2. -/
theorem concaveOn_of_constant_le {C A B l r : ℝ}
    (hpos : ∀ t ∈ Icc l r, C ≤ value C A B t) :
    ConcaveOn ℝ (Icc l r) (value C A B) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc l r)
    (f' := fun t => -A * Real.sin t + B * Real.cos t)
    (f'' := fun t => -A * Real.cos t - B * Real.sin t)
  · unfold value
    fun_prop
  · intro t _
    exact (hasDerivAt_value C A B t).hasDerivWithinAt
  · intro t _
    have h : HasDerivAt (fun t => -A * Real.sin t + B * Real.cos t)
        (-A * Real.cos t - B * Real.sin t) t := by
      convert ((Real.hasDerivAt_sin t).const_mul (-A)).add
        ((Real.hasDerivAt_cos t).const_mul B) using 1 <;> ring
    exact h.hasDerivWithinAt
  · intro t ht
    have h := hpos t (interior_subset ht)
    dsimp [value] at h
    linarith

/-- Two endpoint calibrations imply the entire affine lower calibration.
This is used separately on the natural four harmonic pieces of W. -/
theorem affine_lower_of_endpoints {C A B l r L k t : ℝ}
    (hlr : l < r) (ht : t ∈ Icc l r)
    (hpos : ∀ u ∈ Icc l r, C ≤ value C A B u)
    (hl : k * (L - l) ≤ value C A B l)
    (hr : k * (L - r) ≤ value C A B r) :
    k * (L - t) ≤ value C A B t := by
  let a := (r - t) / (r - l)
  let b := (t - l) / (r - l)
  have hd : 0 < r - l := sub_pos.mpr hlr
  have ha : 0 ≤ a := div_nonneg (by linarith [ht.2]) hd.le
  have hb : 0 ≤ b := div_nonneg (by linarith [ht.1]) hd.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [ne_of_gt hd]
    <;> ring
  have hpoint : a * l + b * r = t := by
    dsimp [a, b]
    field_simp [ne_of_gt hd]
    <;> ring
  have hconcave := (concaveOn_of_constant_le hpos).2
    (show l ∈ Icc l r from ⟨le_rfl, hlr.le⟩)
    (show r ∈ Icc l r from ⟨hlr.le, le_rfl⟩) ha hb hab
  change a * value C A B l + b * value C A B r ≤
    value C A B (a * l + b * r) at hconcave
  rw [hpoint] at hconcave
  have hla := mul_le_mul_of_nonneg_left hl ha
  have hra := mul_le_mul_of_nonneg_left hr hb
  have hlinear : a * (k * (L - l)) + b * (k * (L - r)) = k * (L - t) := by
    calc
      _ = k * (L * (a + b) - (a * l + b * r)) := by ring
      _ = _ := by rw [hab, hpoint, mul_one]
  linarith

end Linderholm.HarmonicCell
