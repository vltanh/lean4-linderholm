module

public import Mathlib

@[expose] public section

/-!
# Positivity of finite polynomial certificates

This is an uncompiled Lean draft. The declarations below concern exact real
algebra; they do not assume the geometric extremal theorem.

The Bernstein representation is deliberately an explicit premise of the generic
transfer lemma. A separate module checks the representation for the sixteen
specific rational-center polynomials. Enclosing the true transcendental
coefficients remains a separate analytic obligation.
-/

namespace Linderholm.Certificate

open scoped BigOperators

/-- A finite power expansion, with the degree bound included in the definition. -/
noncomputable def powerSum (d : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), c k * x ^ k

theorem powerSum_nonneg (d : ℕ) (c : ℕ → ℝ) (x : ℝ)
    (hc : ∀ k ≤ d, 0 ≤ c k) (hx : 0 ≤ x) :
    0 ≤ powerSum d c x := by
  unfold powerSum
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg
    (hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (pow_nonneg hx k)

theorem powerSum_pos (d : ℕ) (c : ℕ → ℝ) (x : ℝ)
    (hc : ∀ k ≤ d, 0 ≤ c k) (hc0 : 0 < c 0) (hx : 0 ≤ x) :
    0 < powerSum d c x := by
  have hnonneg : ∀ k ∈ Finset.range (d + 1), 0 ≤ c k * x ^ k := by
    intro k hk
    exact mul_nonneg
      (hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
      (pow_nonneg hx k)
  have hterm : 0 < c 0 * x ^ 0 := by simpa using hc0
  unfold powerSum
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum hnonneg (by simp : 0 ∈ Finset.range (d + 1)))

/-- Homogeneous Bernstein weight. There is no division at either endpoint. -/
noncomputable def bernsteinWeight (d k : ℕ) (A B x : ℝ) : ℝ :=
  (Nat.choose d k : ℝ) * (x - A) ^ k * (B - x) ^ (d - k)

/-- The numerator of the Bernstein representation on [A,B]. -/
noncomputable def bernsteinExpansion (d : ℕ) (A B : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), c k * bernsteinWeight d k A B x

theorem bernsteinWeight_nonneg (d k : ℕ) (A B x : ℝ)
    (hA : A ≤ x) (hB : x ≤ B) :
    0 ≤ bernsteinWeight d k A B x := by
  unfold bernsteinWeight
  exact mul_nonneg
    (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hA) k))
    (pow_nonneg (sub_nonneg.mpr hB) (d - k))

@[simp] theorem bernsteinWeight_zero (d : ℕ) (A B x : ℝ) :
    bernsteinWeight d 0 A B x = (B - x) ^ d := by
  simp [bernsteinWeight]

@[simp] theorem bernsteinWeight_self (d : ℕ) (A B x : ℝ) :
    bernsteinWeight d d A B x = (x - A) ^ d := by
  simp [bernsteinWeight]

theorem bernsteinExpansion_nonneg (d : ℕ) (A B : ℝ)
    (c : ℕ → ℝ) (x : ℝ)
    (hc : ∀ k ≤ d, 0 ≤ c k) (hx : x ∈ Set.Icc A B) :
    0 ≤ bernsteinExpansion d A B c x := by
  unfold bernsteinExpansion
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg
    (hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (bernsteinWeight_nonneg d k A B x hx.1 hx.2)

/-- Positive endpoint coefficients make the Bernstein numerator positive even
at x=A or x=B; no limit or endpoint continuity argument is needed. -/
theorem bernsteinExpansion_pos (d : ℕ) (A B : ℝ)
    (c : ℕ → ℝ) (x : ℝ)
    (hAB : A < B) (hc : ∀ k ≤ d, 0 ≤ c k)
    (hc0 : 0 < c 0) (hcd : 0 < c d) (hx : x ∈ Set.Icc A B) :
    0 < bernsteinExpansion d A B c x := by
  have hnonneg : ∀ k ∈ Finset.range (d + 1),
      0 ≤ c k * bernsteinWeight d k A B x := by
    intro k hk
    exact mul_nonneg
      (hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
      (bernsteinWeight_nonneg d k A B x hx.1 hx.2)
  unfold bernsteinExpansion
  by_cases hxB : x < B
  · have hterm : 0 < c 0 * bernsteinWeight d 0 A B x := by
      rw [bernsteinWeight_zero]
      exact mul_pos hc0 (pow_pos (sub_pos.mpr hxB) d)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum hnonneg (by simp : 0 ∈ Finset.range (d + 1)))
  · have hxeq : x = B := le_antisymm hx.2 (le_of_not_gt hxB)
    have hAx : 0 < x - A := by rw [hxeq]; exact sub_pos.mpr hAB
    have hterm : 0 < c d * bernsteinWeight d d A B x := by
      rw [bernsteinWeight_self]
      exact mul_pos hcd (pow_pos hAx d)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum hnonneg (by simp : d ∈ Finset.range (d + 1)))

/-- The representation equality is a real algebraic identity, not an oracle. -/
theorem positive_of_bernstein_representation
    (d : ℕ) (A B : ℝ) (c : ℕ → ℝ) (P : ℝ → ℝ) (x : ℝ)
    (hAB : A < B) (hc : ∀ k ≤ d, 0 < c k)
    (hx : x ∈ Set.Icc A B)
    (hrep : (B - A) ^ d * P x = bernsteinExpansion d A B c x) :
    0 < P x := by
  have he := bernsteinExpansion_pos d A B c x hAB
    (fun k hk => (hc k hk).le) (hc 0 (Nat.zero_le d)) (hc d le_rfl) hx
  have hden : 0 ≤ (B - A) ^ d :=
    (pow_pos (sub_pos.mpr hAB) d).le
  by_contra hp
  have hprod : (B - A) ^ d * P x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hden (le_of_not_gt hp)
  rw [hrep] at hprod
  exact (not_lt_of_ge hprod) he

/-- A strictly positive center margin absorbs a certified coefficient error. -/
theorem coefficient_positive_of_abs_error (actual center error lower : ℝ)
    (herror : error < lower) (hcenter : lower ≤ center)
    (hclose : |actual - center| ≤ error) :
    0 < actual := by
  have hlow := (abs_le.mp hclose).1
  linarith

theorem positive_of_perturbed_bernstein_representation
    (d : ℕ) (A B lower error : ℝ)
    (center actual : ℕ → ℝ) (P : ℝ → ℝ) (x : ℝ)
    (hAB : A < B) (herror : error < lower)
    (hcenter : ∀ k ≤ d, lower ≤ center k)
    (hclose : ∀ k ≤ d, |actual k - center k| ≤ error)
    (hx : x ∈ Set.Icc A B)
    (hrep : (B - A) ^ d * P x = bernsteinExpansion d A B actual x) :
    0 < P x := by
  apply positive_of_bernstein_representation d A B actual P x hAB
  · intro k hk
    exact coefficient_positive_of_abs_error (actual k) (center k) error lower
      herror (hcenter k hk) (hclose k hk)
  · exact hx
  · exact hrep

/-- An explicit linear transformation of power coefficients is stable in a
weighted coefficient norm. The weight bounds must be supplied and proved. -/
theorem transformed_coefficient_error_le
    (s : Finset ℕ) (p q weight bound : ℕ → ℝ)
    (hweight : ∀ i ∈ s, 0 ≤ weight i)
    (hbound : ∀ i ∈ s, weight i ≤ bound i) :
    |∑ i ∈ s, (p i - q i) * weight i| ≤
      ∑ i ∈ s, |p i - q i| * bound i := by
  calc
    |∑ i ∈ s, (p i - q i) * weight i|
        ≤ ∑ i ∈ s, |(p i - q i) * weight i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, |p i - q i| * weight i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul, abs_of_nonneg (hweight i hi)]
    _ ≤ ∑ i ∈ s, |p i - q i| * bound i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hbound i hi) (abs_nonneg _)

end Linderholm.Certificate
