module

public import Mathlib

@[expose] public section

/-!
# The eight-point projection estimate

This is the finite-dimensional core of the manuscript's projected-curvature
energy bound. Every declaration below has a proof term; none assumes a Fourier
or geometric conclusion. The passage from orbitwise projection to an integral
and Parseval remains a separate analytic task.

Uncompiled draft. No Lean process was run when this file was prepared.
-/

namespace Linderholm.Octagonal

/-- Two opposite diagonals of the unit square have total absolute value at
most two. This elementary identity is the key to the sharp cube bound. -/
theorem diagonal_abs_le_two {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x - y| + |x + y| ≤ 2 := by
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  by_cases hm : 0 ≤ x - y
  · by_cases hp : 0 ≤ x + y
    · rw [abs_of_nonneg hm, abs_of_nonneg hp]
      linarith
    · rw [abs_of_nonneg hm, abs_of_neg (lt_of_not_ge hp)]
      linarith
  · by_cases hp : 0 ≤ x + y
    · rw [abs_of_neg (lt_of_not_ge hm), abs_of_nonneg hp]
      linarith
    · rw [abs_of_neg (lt_of_not_ge hm), abs_of_neg (lt_of_not_ge hp)]
      linarith

/-- Multiplication by a real scalar of absolute value at most one. -/
theorem product_le_abs {x y : ℝ} (hx : |x| ≤ 1) :
    x * y ≤ |y| := by
  calc
    x * y ≤ |x * y| := le_abs_self _
    _ = |x| * |y| := abs_mul _ _
    _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ = |y| := one_mul _

/-- The mixed term in the two projection coordinates is bounded by two. -/
theorem mixed_term_le_two {x₀ x₁ x₂ x₃ : ℝ}
    (h₀ : |x₀| ≤ 1) (h₁ : |x₁| ≤ 1)
    (h₂ : |x₂| ≤ 1) (h₃ : |x₃| ≤ 1) :
    x₀ * (x₁ - x₃) + x₂ * (x₁ + x₃) ≤ 2 := by
  calc
    x₀ * (x₁ - x₃) + x₂ * (x₁ + x₃)
        ≤ |x₁ - x₃| + |x₁ + x₃| :=
      add_le_add (product_le_abs h₀) (product_le_abs h₂)
    _ ≤ 2 := diagonal_abs_le_two h₁ h₃

/-- The squared coordinate bound, with its factorization supplied explicitly. -/
theorem square_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have h₁ : 0 ≤ 1 - x := by linarith
  have h₂ : 0 ≤ 1 + x := by linarith
  nlinarith [mul_nonneg h₁ h₂]

/-- Real coordinate of the discrete frequency-one projection.
The factor sqrt(2)/2 equals 1/sqrt(2), but avoids a variable denominator. -/
noncomputable def projectionA (x₀ x₁ x₃ : ℝ) : ℝ :=
  (x₀ + (x₁ - x₃) * Real.sqrt 2 / 2) / 4

/-- Imaginary coordinate of the discrete frequency-one projection. -/
noncomputable def projectionB (x₁ x₂ x₃ : ℝ) : ℝ :=
  (x₂ + (x₁ + x₃) * Real.sqrt 2 / 2) / 4

/-- Exact expansion before the four scalar square bounds are applied. -/
theorem projection_energy_identity (x₀ x₁ x₂ x₃ : ℝ) :
    projectionA x₀ x₁ x₃ ^ 2 + projectionB x₁ x₂ x₃ ^ 2 =
      (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 +
        Real.sqrt 2 * (x₀ * (x₁ - x₃) + x₂ * (x₁ + x₃))) / 16 := by
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    projectionA x₀ x₁ x₃ ^ 2 + projectionB x₁ x₂ x₃ ^ 2 =
      (x₀ ^ 2 + x₂ ^ 2 + (Real.sqrt 2 ^ 2 / 2) * (x₁ ^ 2 + x₃ ^ 2) +
        Real.sqrt 2 * (x₀ * (x₁ - x₃) + x₂ * (x₁ + x₃))) / 16 := by
          unfold projectionA projectionB
          ring
    _ = _ := by rw [hs]; ring

/-- Sharp cube estimate for the octagonal projection.

This is the finite-dimensional assertion used in the projected curvature
lemma. It does not by itself assert Parseval or an enclosure theorem. -/
theorem projection_energy_le {x₀ x₁ x₂ x₃ : ℝ}
    (h₀ : |x₀| ≤ 1) (h₁ : |x₁| ≤ 1)
    (h₂ : |x₂| ≤ 1) (h₃ : |x₃| ≤ 1) :
    projectionA x₀ x₁ x₃ ^ 2 + projectionB x₁ x₂ x₃ ^ 2 ≤
      (2 + Real.sqrt 2) / 8 := by
  rw [projection_energy_identity]
  have hs : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hc := mul_le_mul_of_nonneg_left (mixed_term_le_two h₀ h₁ h₂ h₃) hs
  have hq₀ := square_le_one h₀
  have hq₁ := square_le_one h₁
  have hq₂ := square_le_one h₂
  have hq₃ := square_le_one h₃
  nlinarith

/-- The bound is attained at a vertex of the cube. -/
theorem projection_energy_attained :
    projectionA 1 1 1 ^ 2 + projectionB 1 1 1 ^ 2 =
      (2 + Real.sqrt 2) / 8 := by
  rw [projection_energy_identity]
  ring

/-- Eight equally spaced samples with the antipodal relation, written in
coordinates. Their mean square equals half the projection energy. -/
theorem orbit_mean_square (a b : ℝ) :
    (a ^ 2 + ((a + b) / Real.sqrt 2) ^ 2 + b ^ 2 +
      ((b - a) / Real.sqrt 2) ^ 2 + (-a) ^ 2 +
      ((-a - b) / Real.sqrt 2) ^ 2 + (-b) ^ 2 +
      ((a - b) / Real.sqrt 2) ^ 2) / 8 = (a ^ 2 + b ^ 2) / 2 := by
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [div_pow, hs]
  ring

end Linderholm.Octagonal
