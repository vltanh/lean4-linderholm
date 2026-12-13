/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.UnrestrictedPentagonCertificates

/-!
# Rational algebra for a continuum roof witness

Uncompiled source draft. The constants and rational inequalities below
support the hand construction studied in `research/unrestricted/continuum_sharp.py`.
They are recomputed by ordinary proof tactics; the Python output is not a
premise and no numerical oracle is imported.

This module does not construct the continuum convex body, integrate its area,
establish contact-point membership, or prove a sharp unrestricted constant.
In particular `areaCap` is a rational constant, not a formalized geometric
area bound. The body-level containment and integral arguments remain separate
written proofs. No Lean, Lake, compilation, kernel replay, or CI was run.
-/

@[expose] public section
noncomputable section

namespace Linderholm.UnrestrictedContinuumAlgebra

def b : ℝ := 273 / 250
def h : ℝ := 29391 / 20000
def B : ℝ := b + 1
def d : ℝ := b - 1
def M : ℝ := 6903991800306783 / 2168041202500000
def sideSlope : ℝ := d / h

def k : ℝ := 15227 / 10000
def firstCut : ℝ := 3 / 50
def secondCut : ℝ := 71 / 100

def areaCap : ℝ := 314281507 / 100000000
def ratioTarget : ℝ := 101324369 / 50000000

theorem parameters_positive : 1 < b ∧ 1 < h ∧ 0 < d ∧ 0 < B := by
  norm_num [b, h, d, B]

theorem product_target_range : (318 : ℝ) / 100 < M ∧ M < 3185 / 1000 := by
  norm_num [M]

theorem shoulder_height_bound : h ^ 2 < b ^ 2 + 1 := by
  norm_num [h, b]

/-- Exact rational target selected by the side-contact formula. -/
theorem side_target_identity :
    2 * b * h * (h ^ 2 - d ^ 2) / (h ^ 2 + d ^ 2) = M := by
  norm_num [b, h, d, M]

/-- The same value after substituting the exact side slope. -/
theorem side_product_identity :
    2 * b * (h - d * sideSlope) / (1 + sideSlope ^ 2) = M := by
  norm_num [b, h, d, M, sideSlope]

theorem base_shoulder_side_identity :
    (B + h * sideSlope) * (h - d * sideSlope) =
      M * (1 + sideSlope ^ 2) := by
  norm_num [b, h, B, d, M, sideSlope]

def centralResidual (x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2 - 1) ^ 2 + 8 * M * y - 4 * M ^ 2

theorem central_at_one_one_neg : centralResidual 1 1 < 0 := by
  norm_num [centralResidual, M]

theorem central_at_one_upper_pos : centralResidual 1 (143 / 100) > 0 := by
  norm_num [centralResidual, M]

theorem central_side_height_gap : (143 : ℝ) / 100 < h - d / 3 := by
  norm_num [h, d, b]

theorem central_at_outer_lower_neg :
    centralResidual (36 / 100) (151 / 100) < 0 := by
  norm_num [centralResidual, M]

theorem central_at_zero_upper_pos : centralResidual 0 (153 / 100) > 0 := by
  norm_num [centralResidual, M]

/-- The explicit rational point used in the small negative-parameter row
has negative quartic residual. Its geometric membership is a separate step. -/
theorem central_at_small_witness_neg : centralResidual (1 / 10) k < 0 := by
  norm_num [centralResidual, M, k]

/-! ## All displayed rational orientation endpoints -/

theorem upward_negative_endpoint_pos : 0 < b * (h + B) - M := by
  norm_num [b, h, B, M]

theorem downward_side_endpoint_pos :
    0 < 2 * h * (h ^ 2 + b ^ 2 - 1) / (h ^ 2 + d ^ 2) - M := by
  norm_num [b, h, d, M]

theorem downward_one_endpoint_pos : 0 < h + B - M := by
  norm_num [h, B, b, M]

theorem negative_small_zero_pos : 0 < B * k - M := by
  norm_num [B, b, k, M]

theorem negative_small_first_pos :
    0 < (B + h * firstCut) * (k - (9 : ℝ) / 10 * firstCut) -
      M * (1 + firstCut ^ 2) := by
  norm_num [B, b, h, k, M, firstCut]

theorem negative_shoulder_first_pos :
    0 < (B + h * firstCut) * (h + d * firstCut) -
      M * (1 + firstCut ^ 2) := by
  norm_num [B, b, h, d, M, firstCut]

theorem negative_shoulder_second_pos :
    0 < (B + h * secondCut) * (h + d * secondCut) -
      M * (1 + secondCut ^ 2) := by
  norm_num [B, b, h, d, M, secondCut]

theorem negative_midpoint_second_pos :
    0 < (b + h * secondCut) * (h + b * secondCut) -
      M * (1 + secondCut ^ 2) := by
  norm_num [b, h, M, secondCut]

theorem negative_midpoint_one_pos : 0 < (b + h) ^ 2 - 2 * M := by
  norm_num [b, h, M]

/-- The stronger rational margins printed in the hand certificate. -/
theorem displayed_rational_margins :
    (7 : ℝ) / 10 < b * (h + B) - M ∧
    (4 : ℝ) / 1000 <
      2 * h * (h ^ 2 + b ^ 2 - 1) / (h ^ 2 + d ^ 2) - M ∧
    (37 : ℝ) / 100 < h + B - M ∧
    (1 : ℝ) / 1000 < B * k - M ∧
    (6 : ℝ) / 1000 <
      (B + h * firstCut) * (k - (9 : ℝ) / 10 * firstCut) -
        M * (1 + firstCut ^ 2) ∧
    (2 : ℝ) / 100 <
      (B + h * firstCut) * (h + d * firstCut) -
        M * (1 + firstCut ^ 2) ∧
    (22 : ℝ) / 1000 <
      (B + h * secondCut) * (h + d * secondCut) -
        M * (1 + secondCut ^ 2) ∧
    (39 : ℝ) / 10000 <
      (b + h * secondCut) * (h + b * secondCut) -
        M * (1 + secondCut ^ 2) ∧
    (19 : ℝ) / 100 < (b + h) ^ 2 - 2 * M ∧
    (58 : ℝ) / 10000 < -centralResidual (1 / 10) k := by
  norm_num [b, h, B, d, M, k, firstCut, secondCut, centralResidual]

/-! ## Exact interval consequences

These reuse the hand interpolation proof for a concave quadratic. Each
statement includes nonnegativity of both affine coordinate factors.
No conclusion about actual points of a geometric body is included.
-/

theorem negative_small_interval {t : ℝ} (ht : 0 ≤ t ∧ t ≤ firstCut) :
    0 ≤ B + h * t ∧ 0 ≤ k + (-(9 : ℝ) / 10) * t ∧
      M * (1 + t ^ 2) ≤ (B + h * t) * (k + (-(9 : ℝ) / 10) * t) := by
  apply UnrestrictedPentagonCertificates.affine_product_certificate
    (l := 0) (h := firstCut) (by norm_num [firstCut]) ht
  all_goals norm_num [B, b, h, k, M, firstCut]

theorem negative_shoulder_interval {t : ℝ}
    (ht : firstCut ≤ t ∧ t ≤ secondCut) :
    0 ≤ B + h * t ∧ 0 ≤ h + d * t ∧
      M * (1 + t ^ 2) ≤ (B + h * t) * (h + d * t) := by
  apply UnrestrictedPentagonCertificates.affine_product_certificate
    (l := firstCut) (h := secondCut)
    (by norm_num [firstCut, secondCut]) ht
  all_goals norm_num [B, b, h, d, M, firstCut, secondCut]

theorem negative_midpoint_interval {t : ℝ} (ht : secondCut ≤ t ∧ t ≤ 1) :
    0 ≤ b + h * t ∧ 0 ≤ h + b * t ∧
      M * (1 + t ^ 2) ≤ (b + h * t) * (h + b * t) := by
  apply UnrestrictedPentagonCertificates.affine_product_certificate
    (l := secondCut) (h := 1) (by norm_num [secondCut]) ht
  all_goals norm_num [b, h, M, secondCut]

/-! ## A rational bracket for the shoulder tangent parameter -/

def shoulderPolynomial (t : ℝ) : ℝ :=
  (M + h * B) * t ^ 2 + (h ^ 2 - B ^ 2) * t + M - h * B

def shoulderLo : ℝ := 597663637779305 / 10000000000000000
def shoulderHi : ℝ := 597663637779307 / 10000000000000000

theorem shoulder_lower_sign : 0 < shoulderPolynomial shoulderLo := by
  norm_num [shoulderPolynomial, shoulderLo, M, h, B, b]

theorem shoulder_upper_sign : shoulderPolynomial shoulderHi < 0 := by
  norm_num [shoulderPolynomial, shoulderHi, M, h, B, b]

theorem shoulder_bracket_order :
    0 < shoulderLo ∧ shoulderLo < shoulderHi ∧ shoulderHi < sideSlope := by
  norm_num [shoulderLo, shoulderHi, sideSlope, d, h, b]

/-! ## Arithmetic margin for the stated continuum lower bound -/

theorem area_cap_positive : 0 < areaCap := by
  norm_num [areaCap]

theorem ratio_target_positive : 0 < ratioTarget := by
  norm_num [ratioTarget]

/-- Pure rational comparison. The written proof must separately establish
that the constructed body's area is smaller than `areaCap`. -/
theorem product_target_dominates_area_cap : ratioTarget * areaCap < 2 * M := by
  norm_num [ratioTarget, areaCap, M]

theorem continuum_target_exceeds_polygon_target :
    (633277 : ℝ) / 312500 < ratioTarget := by
  norm_num [ratioTarget]

end Linderholm.UnrestrictedContinuumAlgebra
