/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Exact algebra for unrestricted polygon reduction and roof envelopes

Uncompiled source draft. The actual geometric reduction and branch analysis
are proved in `docs/unrestricted/geometry-reduction.md`. This module proves
the algebra used there. It does not assert that an arbitrary collection of
roof arcs is a convex body or a global extremizer.
-/

@[expose] public section
noncomputable section

namespace Linderholm.UnrestrictedGeometryReduction

def legAspectArea (X Y s : ℝ) : ℝ := (X + s * Y) ^ 2 / (2 * s)

theorem legAspect_gap (X Y s : ℝ) (hs : s ≠ 0) :
    legAspectArea X Y s - 2 * X * Y = (X - s * Y) ^ 2 / (2 * s) := by
  unfold legAspectArea
  field_simp [hs]
  <;> ring

theorem legAspect_lower_bound (X Y s : ℝ) (hs : 0 < s) :
    2 * X * Y ≤ legAspectArea X Y s := by
  have h := div_nonneg (sq_nonneg (X - s * Y)) (by positivity : 0 ≤ 2 * s)
  rw [← legAspect_gap X Y s (ne_of_gt hs)] at h
  linarith

theorem legAspect_attains (X Y : ℝ) (hY : Y ≠ 0) (hX : X ≠ 0) :
    legAspectArea X Y (X / Y) = 2 * X * Y := by
  unfold legAspectArea
  field_simp [hY, hX]
  <;> ring

def hypotenusePolynomial (A B C t : ℝ) : ℝ := A + B * t + C * t ^ 2

def hypotenuseArea (A B C D t : ℝ) : ℝ :=
  hypotenusePolynomial A B C t ^ 2 / (2 * D * t * (1 + t ^ 2))

def hypotenuseStationarity (A B C t : ℝ) : ℝ :=
  C * t ^ 4 - B * t ^ 3 + 3 * (C - A) * t ^ 2 + B * t - A

/-- The derivative numerator after removing the positive polynomial factor. -/
theorem hypotenuseStationarity_expansion (A B C t : ℝ) :
    2 * (B + 2 * C * t) * t * (1 + t ^ 2) -
      hypotenusePolynomial A B C t * (1 + 3 * t ^ 2) =
        hypotenuseStationarity A B C t := by
  unfold hypotenusePolynomial hypotenuseStationarity
  ring

theorem hypotenuseArea_lower_iff (A B C D t q : ℝ)
    (hD : 0 < D) (ht : 0 < t) :
    q ≤ hypotenuseArea A B C D t ↔
      q * (2 * D * t * (1 + t ^ 2)) ≤ hypotenusePolynomial A B C t ^ 2 := by
  unfold hypotenuseArea
  exact le_div_iff₀ (by positivity)

/-- The sinusoid amplitude identity in the proof that a minimum has a flush side. -/
theorem contact_amplitude_identity (ax ay bx byv : ℝ) :
    (ax * byv + ay * bx) ^ 2 + (ay * byv - ax * bx) ^ 2 =
      (ax ^ 2 + ay ^ 2) * (bx ^ 2 + byv ^ 2) := by
  ring

theorem contact_amplitude_dominates_determinant (ax ay bx byv : ℝ) :
    (ax * byv - ay * bx) ^ 2 ≤
      (ax * byv + ay * bx) ^ 2 + (ay * byv - ax * bx) ^ 2 := by
  have h := sq_nonneg (ax * bx + ay * byv)
  nlinarith

theorem contact_rotation_expansion (ax ay bx byv c s : ℝ) :
    2 * (ax * c + ay * s) * (-bx * s + byv * c) =
      (ax * byv - ay * bx) * (c ^ 2 + s ^ 2) +
      (ax * byv + ay * bx) * (c ^ 2 - s ^ 2) +
      (ay * byv - ax * bx) * (2 * c * s) := by
  ring

def centralA (x y : ℝ) : ℝ := x * y
def centralB (x y : ℝ) : ℝ := (1 - x ^ 2 + y ^ 2) / 2

def CentralRoof (M x y : ℝ) : Prop :=
  (x ^ 2 + y ^ 2 - 1) ^ 2 = 4 * M * (M - 2 * y)

theorem central_product_expansion (x y c s : ℝ) :
    ((x + 1) * c + y * s) * ((1 - x) * s + y * c) =
      y * (c ^ 2 + s ^ 2) + centralA x y * (c ^ 2 - s ^ 2) +
        centralB x y * (2 * c * s) := by
  unfold centralA centralB
  ring

theorem central_envelope_identity (M x y : ℝ) :
    4 * ((M - y) ^ 2 - (centralA x y ^ 2 + centralB x y ^ 2)) =
      4 * M * (M - 2 * y) - (x ^ 2 + y ^ 2 - 1) ^ 2 := by
  unfold centralA centralB
  ring

theorem central_norm_identity {M x y : ℝ} (h : CentralRoof M x y) :
    centralA x y ^ 2 + centralB x y ^ 2 = (M - y) ^ 2 := by
  have hi := central_envelope_identity M x y
  unfold CentralRoof at h
  rw [h] at hi
  linarith

theorem central_envelope_attains {M x y : ℝ}
    (h : CentralRoof M x y) (hgap : M - y ≠ 0) :
    y + centralA x y * (centralA x y / (M - y)) +
      centralB x y * (centralB x y / (M - y)) = M := by
  have hn := central_norm_identity h
  field_simp [hgap]
  nlinarith [hn]

/-- A point on the correct quartic branch has product at most M in every
normalized doubled-angle direction. -/
theorem central_envelope_upper {M x y c s : ℝ}
    (h : CentralRoof M x y) (hgap : y ≤ M) (hunit : c ^ 2 + s ^ 2 = 1) :
    y + centralA x y * c + centralB x y * s ≤ M := by
  have hn := central_norm_identity h
  have hid :
      (centralA x y * c + centralB x y * s) ^ 2 +
      (centralA x y * s - centralB x y * c) ^ 2 =
      (centralA x y ^ 2 + centralB x y ^ 2) * (c ^ 2 + s ^ 2) := by
    ring
  rw [hn, hunit, mul_one] at hid
  nlinarith [sq_nonneg (centralA x y * s - centralB x y * c)]

def parabolicSupport (M B h t : ℝ) : ℝ :=
  M * (1 + t ^ 2) / (B - h * t) - t

def parabolicX (M B h t : ℝ) : ℝ :=
  M * (2 * B * t - h * t ^ 2 + h) / (B - h * t) ^ 2 - 1

def parabolicY (M B h t : ℝ) : ℝ :=
  parabolicSupport M B h t - t * parabolicX M B h t

theorem parabolic_envelope_product (M B h t : ℝ)
    (hden : B - h * t ≠ 0) :
    (B - h * t) *
        (parabolicY M B h t + (parabolicX M B h t + 1) * t) =
      M * (1 + t ^ 2) := by
  unfold parabolicY parabolicSupport
  field_simp [hden]
  <;> ring

theorem parabolic_discriminant (M B h x y : ℝ) :
    (B * (x + 1) - h * y) ^ 2 +
        4 * (h * (x + 1) + M) * (B * y - M) =
      (B * (x + 1) + h * y) ^ 2 -
        4 * M * (M + h * (x + 1) - B * y) := by
  ring

theorem parabolic_envelope_equation (M B h t : ℝ)
    (hden : B - h * t ≠ 0) :
    (B * (parabolicX M B h t + 1) + h * parabolicY M B h t) ^ 2 =
      4 * M * (M + h * (parabolicX M B h t + 1) -
        B * parabolicY M B h t) := by
  unfold parabolicY parabolicX parabolicSupport
  field_simp [hden]
  <;> ring

/-- Clearing the denominator in the second derivative of the support profile. -/
theorem parabolic_second_derivative_numerator (B h t : ℝ) :
    (2 * B - 2 * h * t) * (B - h * t) +
      2 * h * (2 * B * t - h * t ^ 2 + h) = 2 * (B ^ 2 + h ^ 2) := by
  ring

end Linderholm.UnrestrictedGeometryReduction
