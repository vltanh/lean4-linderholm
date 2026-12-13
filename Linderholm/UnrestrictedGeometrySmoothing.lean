/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.Similarity

/-!
# Explicit smoothing of the published pentagonal obstruction

Uncompiled source draft. The original pentagon and its exact enclosing-triangle
ratio are due to John W. G. Seamons (2026), DOI 10.5281/zenodo.24095174.

This module proves actual set inclusions for an explicit exponential sublevel
set, its reflection symmetry, an algebraic positivity statement for its Hessian
quadratic form, and a general geometric sandwich-transfer lemma. It does not
claim a Lean proof of the published pentagon certificate, the differential
identification of the Hessian, or real-analytic regularity of the level curve.
The latter steps are supplied in the accompanying written argument.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Linderholm.UnrestrictedSmoothing

/-- Outward facet deficits; nonpositive values describe the published pentagon. -/
def facetSlack (z : Plane) : Fin 5 → ℝ :=
  ![-z 1,
    55 * z 0 - 3 * z 1 - 2090,
    2 * z 0 + 41 * z 1 - 2337,
    -2 * z 0 + 41 * z 1 - 2337,
    -55 * z 0 - 3 * z 1 - 2090]

def pentagon : Set Plane := {z | ∀ i, facetSlack z i ≤ 0}

def potential (z : Plane) : ℝ :=
  ∑ i : Fin 5, Real.exp (100 * facetSlack z i)

def smoothedPentagon : Set Plane := {z | potential z ≤ 1}

/-- Homothety of ratio 999/1000 about the interior point (0,28). -/
def shrink (z : Plane) : Plane :=
  !₂[(999 / 1000 : ℝ) * z 0,
    28 + (999 / 1000 : ℝ) * (z 1 - 28)]

def reflection (z : Plane) : Plane := !₂[-z 0, z 1]

theorem potential_reflection (z : Plane) :
    potential (reflection z) = potential z := by
  simp [potential, facetSlack, reflection, Fin.sum_univ_succ]
  <;> ring

theorem reflection_mem_iff (z : Plane) :
    reflection z ∈ smoothedPentagon ↔ z ∈ smoothedPentagon := by
  change potential (reflection z) ≤ 1 ↔ potential z ≤ 1
  rw [potential_reflection]

theorem smoothedPentagon_subset : smoothedPentagon ⊆ pentagon := by
  intro z hz i
  have hi : Real.exp (100 * facetSlack z i) ≤ potential z := by
    exact Finset.single_le_sum
      (fun j _ => (Real.exp_pos (100 * facetSlack z j)).le)
      (Finset.mem_univ i)
  have he : Real.exp (100 * facetSlack z i) ≤ 1 := hi.trans hz
  have h := Real.exp_le_one_iff.mp he
  linarith

/-- A small exact exponential estimate, with no decimal evaluation. -/
theorem five_exp_neg_lt_one :
    5 * Real.exp (-(14 / 5 : ℝ)) < 1 := by
  have h₁ := Real.add_one_le_exp (7 / 5 : ℝ)
  have hpos := Real.exp_pos (7 / 5 : ℝ)
  have hsq : (5 : ℝ) < Real.exp (7 / 5 : ℝ) ^ 2 := by
    nlinarith
  have hadd : (14 / 5 : ℝ) = 7 / 5 + 7 / 5 := by norm_num
  have hbig : (5 : ℝ) < Real.exp (14 / 5 : ℝ) := by
    rw [hadd, Real.exp_add]
    nlinarith [hsq]
  rw [Real.exp_neg]
  have hden := Real.exp_pos (14 / 5 : ℝ)
  have h := (div_lt_one hden).2 hbig
  simpa only [div_eq_mul_inv] using h

theorem facetSlack_shrink_le {z : Plane} (hz : z ∈ pentagon) (i : Fin 5) :
    facetSlack (shrink z) i ≤ -(7 / 250 : ℝ) := by
  have h₀ := hz (0 : Fin 5)
  have h₁ := hz (1 : Fin 5)
  have h₂ := hz (2 : Fin 5)
  have h₃ := hz (3 : Fin 5)
  have h₄ := hz (4 : Fin 5)
  fin_cases i <;>
    norm_num [facetSlack, shrink] at h₀ h₁ h₂ h₃ h₄ ⊢ <;>
    nlinarith

theorem potential_shrink_lt_one {z : Plane} (hz : z ∈ pentagon) :
    potential (shrink z) < 1 := by
  have hterm (i : Fin 5) :
      Real.exp (100 * facetSlack (shrink z) i) ≤
        Real.exp (-(14 / 5 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h := facetSlack_shrink_le hz i
    nlinarith
  calc
    potential (shrink z) ≤
        ∑ _i : Fin 5, Real.exp (-(14 / 5 : ℝ)) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = 5 * Real.exp (-(14 / 5 : ℝ)) := by simp
    _ < 1 := five_exp_neg_lt_one

theorem shrink_image_subset : shrink '' pentagon ⊆ smoothedPentagon := by
  rintro _ ⟨z, hz, rfl⟩
  exact (potential_shrink_lt_one hz).le

theorem center_mem_pentagon : (!₂[0, 28] : Plane) ∈ pentagon := by
  intro i
  fin_cases i <;> norm_num [facetSlack]

theorem potential_center_lt_one : potential (!₂[0, 28] : Plane) < 1 := by
  have h := potential_shrink_lt_one center_mem_pentagon
  simpa [shrink] using h

/-- The exact second directional derivative apart from the positive factor 10000.
The identification with a second derivative is part of the written proof. -/
def hessianForm (z v : Plane) : ℝ :=
  Real.exp (100 * facetSlack z 0) * (-v 1) ^ 2 +
  Real.exp (100 * facetSlack z 1) * (55 * v 0 - 3 * v 1) ^ 2 +
  Real.exp (100 * facetSlack z 2) * (2 * v 0 + 41 * v 1) ^ 2 +
  Real.exp (100 * facetSlack z 3) * (-2 * v 0 + 41 * v 1) ^ 2 +
  Real.exp (100 * facetSlack z 4) * (-55 * v 0 - 3 * v 1) ^ 2

theorem hessianForm_pos (z v : Plane) (hv : v ≠ 0) :
    0 < hessianForm z v := by
  have h₀ := Real.exp_pos (100 * facetSlack z 0)
  have h₁ := Real.exp_pos (100 * facetSlack z 1)
  have h₂ := mul_nonneg (Real.exp_pos (100 * facetSlack z 2)).le
    (sq_nonneg (2 * v 0 + 41 * v 1))
  have h₃ := mul_nonneg (Real.exp_pos (100 * facetSlack z 3)).le
    (sq_nonneg (-2 * v 0 + 41 * v 1))
  have h₄ := mul_nonneg (Real.exp_pos (100 * facetSlack z 4)).le
    (sq_nonneg (-55 * v 0 - 3 * v 1))
  by_cases hv₁ : v 1 = 0
  · have hv₀ : v 0 ≠ 0 := by
      intro hz
      apply hv
      ext i
      fin_cases i <;> simp [hz, hv₁]
    have hfirst : 0 <
        Real.exp (100 * facetSlack z 1) * (55 * v 0 - 3 * v 1) ^ 2 := by
      apply mul_pos h₁
      apply sq_pos_of_ne_zero
      intro h
      apply hv₀
      rw [hv₁] at h
      linarith
    unfold hessianForm
    rw [hv₁]
    nlinarith
  · have hfirst : 0 < Real.exp (100 * facetSlack z 0) * (-v 1) ^ 2 :=
      mul_pos h₀ (sq_pos_of_ne_zero (neg_ne_zero.mpr hv₁))
    have hsecond := mul_nonneg h₁.le (sq_nonneg (55 * v 0 - 3 * v 1))
    unfold hessianForm
    linarith

def publishedPentagonRatio : ℝ := 794766 / 392605

theorem smoothed_ratio_exact :
    (999 / 1000 : ℝ) ^ 2 * publishedPentagonRatio =
      396588631383 / 196302500000 := by
  norm_num [publishedPentagonRatio]

theorem smoothed_ratio_gt_202 :
    (101 / 50 : ℝ) < (999 / 1000 : ℝ) ^ 2 * publishedPentagonRatio := by
  norm_num [publishedPentagonRatio]

/-- A general actual-body statement. A lower enclosure ratio transfers through
a homothetic sandwich, losing at most the square of the similarity scale.
It imposes no constant-width condition. -/
theorem rightExtremal_of_similarity_sandwich
    (K L : ConvexBody) (S : BodySimilarity) {c : ℝ} (hc : 0 ≤ c)
    (hinner : (S.body K).carrier ⊆ L.carrier)
    (houter : L.carrier ⊆ K.carrier)
    (hK : RightExtremal K c) :
    RightExtremal L (S.scale ^ 2 * c) := by
  have harea : L.area ≤ K.area :=
    ENNReal.toReal_mono K.volume_ne_top (measure_mono houter)
  intro T hT
  have hcontains : T.Contains (S.body K).carrier := hinner.trans hT
  have hbound := (S.rightExtremal_body hK) T hcontains
  rw [S.body_area] at hbound
  have hscaled := mul_le_mul_of_nonneg_left harea
    (mul_nonneg (sq_nonneg S.scale) hc)
  nlinarith

end Linderholm.UnrestrictedSmoothing
