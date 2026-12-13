/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Exact interval certificates for Seamons's pentagon

This uncompiled source draft translates the twelve printed rows in
John W. G. Seamons, "A Pentagonal Counterexample to the Linderholm Conjecture",
10 November 2026, DOI 10.5281/zenodo.24095174, Sections 4--6.

The coordinates, target, and row choices are credited to that preprint.
All interval inequalities below have ordinary Lean proof terms. There is no
external verifier, floating-point premise, numerical optimizer, or angular
sampling premise. The generic interpolation lemmas also apply to new rational
certificates.

This module proves the algebraic certificates and the coverage of their two
parameter charts. A geometric counterexample additionally needs the map from
arbitrary actual triangles to these charts, reflection, convex-hull membership,
and actual Lebesgue area. Those are deliberately not asserted here.
-/

@[expose] public section
noncomputable section

namespace Linderholm.UnrestrictedPentagonCertificates

abbrev Point := ℝ × ℝ

def dot (p q : Point) : ℝ := p.1 * q.1 + p.2 * q.2

def displacement (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

/-- The five vertices, in the published counterclockwise order. -/
def vertex (i : Fin 5) : Point :=
  ![(-38, 0), (38, 0), (41, 55), (0, 57), (-41, 55)] i

def targetProduct : ℝ := 7550277 / 1685

structure Witness where
  sign : ℝ
  lo : ℝ
  hi : ℝ
  i : Fin 5
  j : Fin 5
  k : Fin 5
  tau : ℝ

/-- The exact point on the edge from vertex `k` to vertex `k + 1`. -/
def edgePoint (w : Witness) : Point :=
  ((1 - w.tau) * (vertex w.k).1 + w.tau * (vertex (w.k + 1)).1,
   (1 - w.tau) * (vertex w.k).2 + w.tau * (vertex (w.k + 1)).2)

def x₀ (w : Witness) : ℝ := w.sign * ((edgePoint w).1 - (vertex w.i).1)
def x₁ (w : Witness) : ℝ := w.sign * ((edgePoint w).2 - (vertex w.i).2)
def y₀ (w : Witness) : ℝ := w.sign * ((edgePoint w).2 - (vertex w.j).2)
def y₁ (w : Witness) : ℝ := -w.sign * ((edgePoint w).1 - (vertex w.j).1)

def X (w : Witness) (t : ℝ) : ℝ := x₀ w + x₁ w * t
def Y (w : Witness) (t : ℝ) : ℝ := y₀ w + y₁ w * t
def Q (w : Witness) (t : ℝ) : ℝ :=
  X w t * Y w t - targetProduct * (1 + t ^ 2)

def leadingCoefficient (w : Witness) : ℝ := x₁ w * y₁ w - targetProduct

def rawU (s t : ℝ) : Point := (s, s * t)
def rawV (s t : ℝ) : Point := (-s * t, s)

def normalizedU (s t : ℝ) : Point :=
  (s / Real.sqrt (1 + t ^ 2), s * t / Real.sqrt (1 + t ^ 2))

def normalizedV (s t : ℝ) : Point :=
  (-s * t / Real.sqrt (1 + t ^ 2), s / Real.sqrt (1 + t ^ 2))

theorem normalization_denominator_pos (t : ℝ) : 0 < 1 + t ^ 2 := by
  nlinarith [sq_nonneg t]

theorem sign_sq {s : ℝ} (hs : s = 1 ∨ s = -1) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

theorem normalized_frame {s t : ℝ} (hs : s = 1 ∨ s = -1) :
    dot (normalizedU s t) (normalizedU s t) = 1 ∧
    dot (normalizedV s t) (normalizedV s t) = 1 ∧
    dot (normalizedU s t) (normalizedV s t) = 0 := by
  have hp := normalization_denominator_pos t
  have hd : Real.sqrt (1 + t ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hp)
  have hsq := Real.sq_sqrt (le_of_lt hp)
  have hs2 := sign_sq hs
  have hu : dot (normalizedU s t) (normalizedU s t) =
      s ^ 2 * (1 + t ^ 2) / (Real.sqrt (1 + t ^ 2)) ^ 2 := by
    dsimp [dot, normalizedU]
    field_simp [hd] <;> ring
  have hv : dot (normalizedV s t) (normalizedV s t) =
      s ^ 2 * (1 + t ^ 2) / (Real.sqrt (1 + t ^ 2)) ^ 2 := by
    dsimp [dot, normalizedV]
    field_simp [hd] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hu, hs2, hsq, one_mul]
    exact div_self (ne_of_gt hp)
  · rw [hv, hs2, hsq, one_mul]
    exact div_self (ne_of_gt hp)
  · dsimp [dot, normalizedU, normalizedV]
    ring

theorem X_eq_raw_dot (w : Witness) (t : ℝ) :
    X w t = dot (displacement (edgePoint w) (vertex w.i)) (rawU w.sign t) := by
  dsimp [X, x₀, x₁, dot, displacement, rawU]
  ring

theorem Y_eq_raw_dot (w : Witness) (t : ℝ) :
    Y w t = dot (displacement (edgePoint w) (vertex w.j)) (rawV w.sign t) := by
  dsimp [Y, y₀, y₁, dot, displacement, rawV]
  ring

theorem normalized_dot_X (w : Witness) (t : ℝ) :
    dot (displacement (edgePoint w) (vertex w.i)) (normalizedU w.sign t) =
      X w t / Real.sqrt (1 + t ^ 2) := by
  dsimp [dot, displacement, normalizedU, X, x₀, x₁]
  ring

theorem normalized_dot_Y (w : Witness) (t : ℝ) :
    dot (displacement (edgePoint w) (vertex w.j)) (normalizedV w.sign t) =
      Y w t / Real.sqrt (1 + t ^ 2) := by
  dsimp [dot, displacement, normalizedV, Y, y₀, y₁]
  ring

/-! ## Reusable interval lemmas -/

/-- An affine function nonnegative at both endpoints is nonnegative throughout. -/
theorem affine_nonneg_on_interval {a b l h t : ℝ}
    (hlh : l < h) (ht : l ≤ t ∧ t ≤ h)
    (hl : 0 ≤ a + b * l) (hh : 0 ≤ a + b * h) :
    0 ≤ a + b * t := by
  have hp : 0 < h - l := sub_pos.mpr hlh
  have hleft := mul_nonneg (sub_nonneg.mpr ht.2) hl
  have hright := mul_nonneg (sub_nonneg.mpr ht.1) hh
  have hid : (h - l) * (a + b * t) =
      (h - t) * (a + b * l) + (t - l) * (a + b * h) := by ring
  have hprod : 0 ≤ (h - l) * (a + b * t) := by
    rw [hid]
    exact add_nonneg hleft hright
  by_contra hn
  have hnegative := mul_neg_of_pos_of_neg hp (lt_of_not_ge hn)
  exact (not_lt_of_ge hprod) hnegative

/-- A concave quadratic with nonnegative endpoints is nonnegative throughout. -/
theorem concave_quadratic_nonneg_on_interval {a b c l h t : ℝ}
    (hlh : l < h) (ht : l ≤ t ∧ t ≤ h) (ha : a ≤ 0)
    (hl : 0 ≤ a * l ^ 2 + b * l + c)
    (hh : 0 ≤ a * h ^ 2 + b * h + c) :
    0 ≤ a * t ^ 2 + b * t + c := by
  have hp : 0 < h - l := sub_pos.mpr hlh
  have hleft := mul_nonneg (sub_nonneg.mpr ht.2) hl
  have hright := mul_nonneg (sub_nonneg.mpr ht.1) hh
  have hcurve := mul_nonneg
    (mul_nonneg (neg_nonneg.mpr ha) (le_of_lt hp))
    (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))
  have hid : (h - l) * (a * t ^ 2 + b * t + c) =
      (h - t) * (a * l ^ 2 + b * l + c) +
      (t - l) * (a * h ^ 2 + b * h + c) +
      (-a) * (h - l) * ((t - l) * (h - t)) := by ring
  have hprod : 0 ≤ (h - l) * (a * t ^ 2 + b * t + c) := by
    rw [hid]
    exact add_nonneg (add_nonneg hleft hright) hcurve
  by_contra hn
  have hnegative := mul_neg_of_pos_of_neg hp (lt_of_not_ge hn)
  exact (not_lt_of_ge hprod) hnegative

/-- A general certificate for a lower bound on the product of two affine functions. -/
theorem affine_product_certificate
    {M x0 x1 y0 y1 l h t : ℝ}
    (hlh : l < h) (ht : l ≤ t ∧ t ≤ h)
    (hxl : 0 ≤ x0 + x1 * l) (hxh : 0 ≤ x0 + x1 * h)
    (hyl : 0 ≤ y0 + y1 * l) (hyh : 0 ≤ y0 + y1 * h)
    (hconcave : x1 * y1 - M ≤ 0)
    (hql : M * (1 + l ^ 2) ≤ (x0 + x1 * l) * (y0 + y1 * l))
    (hqh : M * (1 + h ^ 2) ≤ (x0 + x1 * h) * (y0 + y1 * h)) :
    0 ≤ x0 + x1 * t ∧ 0 ≤ y0 + y1 * t ∧
      M * (1 + t ^ 2) ≤ (x0 + x1 * t) * (y0 + y1 * t) := by
  have hx := affine_nonneg_on_interval hlh ht hxl hxh
  have hy := affine_nonneg_on_interval hlh ht hyl hyh
  have hl : 0 ≤ (x1 * y1 - M) * l ^ 2 +
      (x0 * y1 + x1 * y0) * l + (x0 * y0 - M) := by nlinarith [hql]
  have hh : 0 ≤ (x1 * y1 - M) * h ^ 2 +
      (x0 * y1 + x1 * y0) * h + (x0 * y0 - M) := by nlinarith [hqh]
  have hq := concave_quadratic_nonneg_on_interval hlh ht hconcave hl hh
  refine ⟨hx, hy, ?_⟩
  nlinarith [hq]

/-! ## The twelve credited rows and their exact arithmetic checks -/

def row (r : Fin 12) : Witness :=
  ![⟨1, -1, 0, 4, 0, 2, 0⟩,
    ⟨1, 0, 3 / 55, 4, 1, 2, 0⟩,
    ⟨1, 3 / 55, 1 / 2, 0, 1, 2, 0⟩,
    ⟨1, 1 / 2, 2 / 3, 0, 1, 2, 4 / 9⟩,
    ⟨1, 2 / 3, 3 / 4, 0, 1, 2, 2 / 3⟩,
    ⟨1, 3 / 4, 5 / 6, 0, 1, 2, 7 / 9⟩,
    ⟨1, 5 / 6, 1, 0, 1, 2, 8 / 9⟩,
    ⟨-1, -1, -3 / 55, 1, 2, 0, 0⟩,
    ⟨-1, -3 / 55, -2 / 41, 2, 2, 0, 0⟩,
    ⟨-1, -2 / 41, 2 / 41, 2, 3, 0, 0⟩,
    ⟨-1, 2 / 41, 1 / 2, 2, 4, 0, 0⟩,
    ⟨-1, 1 / 2, 1, 2, 4, 0, 1 / 3⟩] r

def RowChecked (w : Witness) : Prop :=
  w.lo < w.hi ∧
  0 ≤ w.tau ∧ w.tau ≤ 1 ∧
  (w.sign = 1 ∨ w.sign = -1) ∧
  0 ≤ X w w.lo ∧ 0 ≤ X w w.hi ∧
  0 ≤ Y w w.lo ∧ 0 ≤ Y w w.hi ∧
  leadingCoefficient w ≤ 0 ∧
  0 ≤ Q w w.lo ∧ 0 ≤ Q w w.hi

/-- Twelve finite proofs by exact rational normalization inside Lean. -/
theorem all_rows_checked (r : Fin 12) : RowChecked (row r) := by
  fin_cases r <;>
    norm_num [RowChecked, row, X, Y, Q, leadingCoefficient,
      x₀, x₁, y₀, y₁, edgePoint, vertex, targetProduct]

theorem checked_row_sound {w : Witness} (hw : RowChecked w)
    {t : ℝ} (ht : w.lo ≤ t ∧ t ≤ w.hi) :
    0 ≤ X w t ∧ 0 ≤ Y w t ∧
      targetProduct * (1 + t ^ 2) ≤ X w t * Y w t := by
  rcases hw with ⟨hlh, _, _, _, hxl, hxh, hyl, hyh, ha, hql, hqh⟩
  have hql' : targetProduct * (1 + w.lo ^ 2) ≤ X w w.lo * Y w w.lo :=
    sub_nonneg.mp hql
  have hqh' : targetProduct * (1 + w.hi ^ 2) ≤ X w w.hi * Y w w.hi :=
    sub_nonneg.mp hqh
  exact affine_product_certificate hlh ht hxl hxh hyl hyh ha hql' hqh'

theorem row_sound (r : Fin 12) {t : ℝ}
    (ht : (row r).lo ≤ t ∧ t ≤ (row r).hi) :
    0 ≤ X (row r) t ∧ 0 ≤ Y (row r) t ∧
      targetProduct * (1 + t ^ 2) ≤ X (row r) t * Y (row r) t :=
  checked_row_sound (all_rows_checked r) ht

theorem row_edge_parameter (r : Fin 12) :
    0 ≤ (row r).tau ∧ (row r).tau ≤ 1 := by
  rcases all_rows_checked r with ⟨_, hlo, hhi, _⟩
  exact ⟨hlo, hhi⟩

theorem row_normalized_product (r : Fin 12) {t : ℝ}
    (ht : (row r).lo ≤ t ∧ t ≤ (row r).hi) :
    targetProduct ≤
      dot (displacement (edgePoint (row r)) (vertex (row r).i))
        (normalizedU (row r).sign t) *
      dot (displacement (edgePoint (row r)) (vertex (row r).j))
        (normalizedV (row r).sign t) := by
  have hp := normalization_denominator_pos t
  have hd : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have hsq := Real.sq_sqrt (le_of_lt hp)
  have hbound := (row_sound r ht).2.2
  rw [normalized_dot_X, normalized_dot_Y]
  have hid : (X (row r) t / Real.sqrt (1 + t ^ 2)) *
      (Y (row r) t / Real.sqrt (1 + t ^ 2)) =
      X (row r) t * Y (row r) t / (1 + t ^ 2) := by
    rw [div_mul_div_comm, ← pow_two]
    rw [hsq]
  rw [hid]
  exact (le_div_iff₀ hp).2 hbound

theorem row_normalized_coordinates (r : Fin 12) {t : ℝ}
    (ht : (row r).lo ≤ t ∧ t ≤ (row r).hi) :
    0 ≤ dot (displacement (edgePoint (row r)) (vertex (row r).i))
      (normalizedU (row r).sign t) ∧
    0 ≤ dot (displacement (edgePoint (row r)) (vertex (row r).j))
      (normalizedV (row r).sign t) := by
  have hsqrt : 0 ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
  have hrow := row_sound r ht
  rw [normalized_dot_X, normalized_dot_Y]
  exact ⟨div_nonneg hrow.1 hsqrt, div_nonneg hrow.2.1 hsqrt⟩

/-! ## Complete coverage of the two printed charts -/

theorem positive_chart_covered {t : ℝ} (hl : -1 ≤ t) (hh : t ≤ 1) :
    ∃ r : Fin 12, (row r).sign = 1 ∧ (row r).lo ≤ t ∧ t ≤ (row r).hi := by
  by_cases h0 : t ≤ 0
  · exact ⟨0, rfl, hl, h0⟩
  by_cases h1 : t ≤ 3 / 55
  · exact ⟨1, rfl, le_of_lt (lt_of_not_ge h0), h1⟩
  by_cases h2 : t ≤ 1 / 2
  · exact ⟨2, rfl, le_of_lt (lt_of_not_ge h1), h2⟩
  by_cases h3 : t ≤ 2 / 3
  · exact ⟨3, rfl, le_of_lt (lt_of_not_ge h2), h3⟩
  by_cases h4 : t ≤ 3 / 4
  · exact ⟨4, rfl, le_of_lt (lt_of_not_ge h3), h4⟩
  by_cases h5 : t ≤ 5 / 6
  · exact ⟨5, rfl, le_of_lt (lt_of_not_ge h4), h5⟩
  exact ⟨6, rfl, le_of_lt (lt_of_not_ge h5), hh⟩

theorem negative_chart_covered {t : ℝ} (hl : -1 ≤ t) (hh : t ≤ 1) :
    ∃ r : Fin 12, (row r).sign = -1 ∧ (row r).lo ≤ t ∧ t ≤ (row r).hi := by
  by_cases h0 : t ≤ -3 / 55
  · exact ⟨7, rfl, hl, h0⟩
  by_cases h1 : t ≤ -2 / 41
  · exact ⟨8, rfl, le_of_lt (lt_of_not_ge h0), h1⟩
  by_cases h2 : t ≤ 2 / 41
  · exact ⟨9, rfl, le_of_lt (lt_of_not_ge h1), h2⟩
  by_cases h3 : t ≤ 1 / 2
  · exact ⟨10, rfl, le_of_lt (lt_of_not_ge h2), h3⟩
  exact ⟨11, rfl, le_of_lt (lt_of_not_ge h3), hh⟩

/-- Every parameter in either printed chart has a sound exact witness. -/
theorem chart_certificate {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (hl : -1 ≤ t) (hh : t ≤ 1) :
    ∃ r : Fin 12, (row r).sign = s ∧
      (0 ≤ (row r).tau ∧ (row r).tau ≤ 1) ∧
      0 ≤ X (row r) t ∧ 0 ≤ Y (row r) t ∧
      targetProduct * (1 + t ^ 2) ≤ X (row r) t * Y (row r) t := by
  have hcoverage : ∃ r : Fin 12,
      (row r).sign = s ∧ (row r).lo ≤ t ∧ t ≤ (row r).hi := by
    rcases hs with rfl | rfl
    · exact positive_chart_covered hl hh
    · exact negative_chart_covered hl hh
  obtain ⟨r, hrs, hrl, hrh⟩ := hcoverage
  exact ⟨r, hrs, row_edge_parameter r, row_sound r ⟨hrl, hrh⟩⟩

theorem target_exceeds_polygon_area : (4427 : ℝ) < targetProduct := by
  norm_num [targetProduct]

theorem exact_ratio_gt_two : (2 : ℝ) < (2 * targetProduct) / 4427 := by
  norm_num [targetProduct]

theorem exact_ratio_value : (2 * targetProduct) / 4427 = (794766 : ℝ) / 392605 := by
  norm_num [targetProduct]

end Linderholm.UnrestrictedPentagonCertificates
