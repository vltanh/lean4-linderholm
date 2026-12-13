/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Scalar algebra for the unrestricted two-cap upper bound

Uncompiled source draft supporting
`docs/unrestricted/universal-upper-continuation.md` and
`docs/unrestricted/cap-inequality-audit.md`.

This Mathlib-only module proves polynomial identities, the three uniform
rational lower bounds for the cap coefficient, a square-root secant bound,
and the four scalar region inequalities used in the written `12/5` proof.
The generic quadratic certificate is proved by completing a square and by
an explicit interpolation identity; no numerical certificate is imported.

This module does not construct diameter coordinates or section functions,
identify an integral with planar area, prove the geometric three-point cap
lemma, or construct an enclosing triangle. In particular it does not state
a body-level unrestricted enclosure theorem with that geometry assumed.
No Lean, Lake, compilation, kernel replay, comparator, or CI was run.
-/

@[expose] public section
noncomputable section

namespace Linderholm.UnrestrictedCapAlgebra

def capNumerator (c m s : ℝ) : ℝ :=
  m - s + (1 - c) * s ^ 2

def capK (c m s : ℝ) : ℝ :=
  capNumerator c m s / (m - c * s)

/-- The numerator after clearing the denominator in `capK ≥ m - δ`. -/
def gapNumerator (c m δ s : ℝ) : ℝ :=
  (1 - c) * s ^ 2 + (c * (m - δ) - 1) * s + m - m ^ 2 + m * δ

/-- Four times the positive quadratic coefficient times the minimum over
the unrestricted variable `s`. Its sign is checked on an interval in `m`. -/
def gapResidual (C δ m : ℝ) : ℝ :=
  4 * (1 - C) * (m - m ^ 2 + m * δ) - (1 - C * (m - δ)) ^ 2

def quadratic (a b d x : ℝ) : ℝ := a * x ^ 2 + b * x + d

/-! ## Exact polynomial factors and positive denominators -/

theorem cap_height_difference_numerator (c C m s : ℝ) :
    capNumerator c m s * (m - C * s) -
        capNumerator C m s * (m - c * s) =
      (C - c) * s * (1 - s) * (s - m) := by
  unfold capNumerator
  ring

theorem cap_sub_m_numerator (c m s : ℝ) :
    capNumerator c m s - m * (m - c * s) =
      (s - m) * ((1 - c) * s + m - 1) := by
  unfold capNumerator
  ring

theorem cap_gap_numerator (c m δ s : ℝ) :
    capNumerator c m s - (m - δ) * (m - c * s) =
      gapNumerator c m δ s := by
  unfold capNumerator gapNumerator
  ring

theorem baseline_square_identity (c m t : ℝ) :
    (1 - c) * t ^ 2 - (2 * m - c) * t + m ^ 2 =
      (m - t) ^ 2 + c * t * (1 - t) := by
  ring

theorem baseline_square_nonneg {c m t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ (1 - c) * t ^ 2 - (2 * m - c) * t + m ^ 2 := by
  rw [baseline_square_identity]
  exact add_nonneg (sq_nonneg (m - t))
    (mul_nonneg (mul_nonneg hc ht) (sub_nonneg.mpr ht₁))

theorem cap_denominator_pos {c m s : ℝ}
    (hc : 0 ≤ c) (hcm : c < m) (hs : s ≤ 1) :
    0 < m - c * s := by
  have hp := mul_nonneg hc (sub_nonneg.mpr hs)
  nlinarith only [hcm, hp]

theorem capK_lower_of_gap {c m δ s : ℝ}
    (hden : 0 < m - c * s) (hgap : 0 ≤ gapNumerator c m δ s) :
    m - δ ≤ capK c m s := by
  unfold capK
  apply (le_div_iff₀ hden).2
  have hid := cap_gap_numerator c m δ s
  linarith

theorem capK_antitone_height {c C m s : ℝ}
    (hcC : c ≤ C) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hms : m ≤ s)
    (hden : 0 < m - c * s) (hdenC : 0 < m - C * s) :
    capK C m s ≤ capK c m s := by
  unfold capK
  apply (div_le_div_iff₀ hdenC hden).2
  have hp : 0 ≤ (C - c) * s * (1 - s) * (s - m) := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hcC) hs₀)
        (sub_nonneg.mpr hs₁)) (sub_nonneg.mpr hms)
  have hid := cap_height_difference_numerator c C m s
  linarith

/-- The exact coefficient bound in the taller-cap region. -/
theorem capK_ge_m {c m s : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hcm : c < m)
    (hms : m ≤ s) (hs₁ : s ≤ 1) (hthreshold : 1 ≤ m * (2 - c)) :
    m ≤ capK c m s := by
  have hden := cap_denominator_pos hc₀ hcm hs₁
  have hstep := mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr hms)
  have hsecond : 0 ≤ (1 - c) * s + m - 1 := by
    nlinarith only [hstep, hthreshold]
  have hp := mul_nonneg (sub_nonneg.mpr hms) hsecond
  unfold capK
  apply (le_div_iff₀ hden).2
  have hid := cap_sub_m_numerator c m s
  linarith

/-! ## A quadratic certificate valid on a whole interval -/

theorem quadratic_nonneg_between {a b d l u x : ℝ}
    (ha : a ≤ 0) (hlu : l < u) (hl : l ≤ x) (hu : x ≤ u)
    (hleft : 0 ≤ quadratic a b d l) (hright : 0 ≤ quadratic a b d u) :
    0 ≤ quadratic a b d x := by
  have hxl : 0 ≤ x - l := sub_nonneg.mpr hl
  have hux : 0 ≤ u - x := sub_nonneg.mpr hu
  have hul : 0 ≤ u - l := le_of_lt (sub_pos.mpr hlu)
  have hna : 0 ≤ -a := neg_nonneg.mpr ha
  have hsum : 0 ≤
      (u - x) * quadratic a b d l + (x - l) * quadratic a b d u +
        (-a) * (x - l) * (u - x) * (u - l) := by
    positivity
  have hid :
      (u - x) * quadratic a b d l + (x - l) * quadratic a b d u +
        (-a) * (x - l) * (u - x) * (u - l) =
      (u - l) * quadratic a b d x := by
    unfold quadratic
    ring
  rw [hid] at hsum
  by_contra hn
  have hneg : quadratic a b d x < 0 := lt_of_not_ge hn
  have hp := mul_neg_of_pos_of_neg (sub_pos.mpr hlu) hneg
  exact (not_lt_of_ge hsum) hp

theorem gap_residual_quadratic (C δ m : ℝ) :
    gapResidual C δ m =
      quadratic (-(2 - C) ^ 2)
        (4 * (1 - C) * (1 + δ) + 2 * C * (1 + C * δ))
        (-(1 + C * δ) ^ 2) m := by
  unfold gapResidual quadratic
  ring

theorem gap_complete_square (C m δ s : ℝ) :
    4 * (1 - C) * gapNumerator C m δ s =
      (2 * (1 - C) * s + C * (m - δ) - 1) ^ 2 + gapResidual C δ m := by
  unfold gapNumerator gapResidual
  ring

theorem gap_above_vertex (C m δ s : ℝ) :
    gapNumerator C m δ s =
      δ * m * (1 - C) +
        (s - m) * ((1 - C) * (s - m) + (2 - C) * m - 1 - C * δ) := by
  unfold gapNumerator
  ring

/-- A sufficient certificate for the polynomial gap on the unbounded range
`m ≥ m₀`, `s ≥ m`. Its premises are scalar endpoint evaluations and the
explicit vertex threshold, not a geometric cap lemma. -/
theorem gap_nonneg_of_certificate {C δ m₀ T m s : ℝ}
    (hC : C < 1) (hδ : 0 ≤ δ) (hm₀ : 0 ≤ m₀) (hinterval : m₀ < T)
    (hthreshold : (2 - C) * T = 1 + C * δ)
    (hleft : 0 ≤ gapResidual C δ m₀) (hright : 0 ≤ gapResidual C δ T)
    (hm : m₀ ≤ m) (hs : m ≤ s) :
    0 ≤ gapNumerator C m δ s := by
  have hH : 0 < 1 - C := by linarith
  have hmpos : 0 ≤ m := le_trans hm₀ hm
  have hsm : 0 ≤ s - m := sub_nonneg.mpr hs
  by_cases hhigh : T ≤ m
  · have hscale := mul_nonneg
      (show 0 ≤ 2 - C by linarith) (sub_nonneg.mpr hhigh)
    have hslope : 0 ≤ (2 - C) * m - 1 - C * δ := by
      nlinarith only [hscale, hthreshold]
    rw [gap_above_vertex]
    have hfirst : 0 ≤ δ * m * (1 - C) := by positivity
    have hinside : 0 ≤ (1 - C) * (s - m) + (2 - C) * m - 1 - C * δ := by
      have hp := mul_nonneg (le_of_lt hH) hsm
      linarith
    exact add_nonneg hfirst (mul_nonneg hsm hinside)
  · have hmT : m ≤ T := le_of_lt (lt_of_not_ge hhigh)
    have hres : 0 ≤ gapResidual C δ m := by
      rw [gap_residual_quadratic]
      apply quadratic_nonneg_between
        (l := m₀) (u := T) (x := m)
        (neg_nonpos.mpr (sq_nonneg (2 - C))) hinterval hm hmT
      · simpa only [gap_residual_quadratic] using hleft
      · simpa only [gap_residual_quadratic] using hright
    have hprod : 0 ≤ 4 * (1 - C) * gapNumerator C m δ s := by
      rw [gap_complete_square]
      exact add_nonneg (sq_nonneg _) hres
    by_contra hn
    have hneg : gapNumerator C m δ s < 0 := lt_of_not_ge hn
    have hp := mul_neg_of_pos_of_neg (show 0 < 4 * (1 - C) by positivity) hneg
    exact (not_lt_of_ge hprod) hp

theorem gap_height_comparison {c C m δ s : ℝ}
    (hc : c ≤ C) (hs₀ : 0 ≤ s) (hms : m ≤ s) (hδ : 0 ≤ δ) :
    gapNumerator C m δ s ≤ gapNumerator c m δ s := by
  have hlast : 0 ≤ s - m + δ := add_nonneg (sub_nonneg.mpr hms) hδ
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) hs₀) hlast
  have hid : gapNumerator c m δ s - gapNumerator C m δ s =
      (C - c) * s * (s - m + δ) := by
    unfold gapNumerator
    ring
  linarith

/-! ## The three uniform coefficient bounds -/

theorem capK_gap_three_fifths {c m s : ℝ}
    (hc₀ : 0 ≤ c) (hc : c ≤ (1 : ℝ) / 2)
    (hm : (3 : ℝ) / 5 ≤ m) (hms : m ≤ s) (hs : s ≤ 1) :
    m - 1 / 48 ≤ capK c m s := by
  have hpoly := gap_nonneg_of_certificate
    (C := (1 : ℝ) / 2) (δ := 1 / 48) (m₀ := 3 / 5) (T := 97 / 144)
    (m := m) (s := s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [gapResidual]) (by norm_num [gapResidual]) hm hms
  have hheight := gap_height_comparison (m := m) (δ := (1 : ℝ) / 48)
    hc (show 0 ≤ s by linarith) hms (by norm_num)
  exact capK_lower_of_gap
    (cap_denominator_pos hc₀ (by linarith) hs) (le_trans hpoly hheight)

theorem capK_gap_five_eighths {c m s : ℝ}
    (hc₀ : 0 ≤ c) (hc : c ≤ (1 : ℝ) / 2)
    (hm : (5 : ℝ) / 8 ≤ m) (hms : m ≤ s) (hs : s ≤ 1) :
    m - 1 / 128 ≤ capK c m s := by
  have hpoly := gap_nonneg_of_certificate
    (C := (1 : ℝ) / 2) (δ := 1 / 128) (m₀ := 5 / 8) (T := 257 / 384)
    (m := m) (s := s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [gapResidual]) (by norm_num [gapResidual]) hm hms
  have hheight := gap_height_comparison (m := m) (δ := (1 : ℝ) / 128)
    hc (show 0 ≤ s by linarith) hms (by norm_num)
  exact capK_lower_of_gap
    (cap_denominator_pos hc₀ (by linarith) hs) (le_trans hpoly hheight)

theorem capK_gap_sixteen_twenty_fifths {c m s : ℝ}
    (hc₀ : 0 ≤ c) (hc : c ≤ (3 : ℝ) / 5)
    (hm : (16 : ℝ) / 25 ≤ m) (hms : m ≤ s) (hs : s ≤ 1) :
    m - 1 / 25 ≤ capK c m s := by
  have hpoly := gap_nonneg_of_certificate
    (C := (3 : ℝ) / 5) (δ := 1 / 25) (m₀ := 16 / 25) (T := 128 / 175)
    (m := m) (s := s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [gapResidual]) (by norm_num [gapResidual]) hm hms
  have hheight := gap_height_comparison (m := m) (δ := (1 : ℝ) / 25)
    hc (show 0 ≤ s by linarith) hms (by norm_num)
  exact capK_lower_of_gap
    (cap_denominator_pos hc₀ (by linarith) hs) (le_trans hpoly hheight)

theorem displayed_residual_endpoints :
    gapResidual (1 / 2) (1 / 48) (3 / 5) = (71 : ℝ) / 230400 ∧
    gapResidual (1 / 2) (1 / 128) (5 / 8) = (31 : ℝ) / 65536 ∧
    gapResidual (3 / 5) (1 / 25) (16 / 25) = 0 := by
  norm_num [gapResidual]

/-! ## Square-root comparisons and the scalar AM-GM step -/

private theorem nonneg_le_of_sq_le {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hn
  have hba : b < a := lt_of_not_ge hn
  have hsum : 0 < a + b := by linarith
  have hp := mul_pos (sub_pos.mpr hba) hsum
  nlinarith only [hp, hsq]

private theorem nonneg_lt_of_sq_lt {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 < b ^ 2) : a < b := by
  by_contra hn
  have hba : b ≤ a := le_of_not_gt hn
  have hp := mul_nonneg (sub_nonneg.mpr hba) (add_nonneg ha hb)
  nlinarith only [hp, hsq]

theorem sqrt_secant_three_fifths {c : ℝ}
    (hc₀ : 0 ≤ c) (hc : c ≤ (1 : ℝ) / 2) :
    1 - 3 * c / 5 ≤ Real.sqrt (1 - c) := by
  have hH : 0 ≤ 1 - c := by linarith
  have hsec : 0 ≤ 1 - 3 * c / 5 := by linarith
  have hp := mul_nonneg hc₀ (show 0 ≤ 5 - 9 * c by linarith)
  have hsq := Real.sq_sqrt hH
  apply nonneg_le_of_sq_le hsec (Real.sqrt_nonneg _)
  nlinarith only [hp, hsq]

theorem sqrt_rational_lower_bounds :
    (63 : ℝ) / 100 < Real.sqrt (2 / 5) ∧
    (77 : ℝ) / 100 < Real.sqrt (3 / 5) := by
  constructor
  · apply nonneg_lt_of_sq_lt (by norm_num) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    norm_num
  · apply nonneg_lt_of_sq_lt (by norm_num) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    norm_num

theorem sqrt_sum_lower {c : ℝ}
    (hc₀ : (2 : ℝ) / 5 ≤ c) (hc₁ : c ≤ (1 : ℝ) / 2) :
    (7 : ℝ) / 5 < Real.sqrt c + Real.sqrt (1 - c) := by
  have hcpos : 0 ≤ c := by linarith
  have hH : 0 ≤ 1 - c := by linarith
  have hx := Real.sqrt_nonneg c
  have hy := Real.sqrt_nonneg (1 - c)
  have hx2 := Real.sq_sqrt hcpos
  have hy2 := Real.sq_sqrt hH
  have hp := mul_nonneg (show 0 ≤ c - (2 : ℝ) / 5 by linarith)
    (show 0 ≤ (3 : ℝ) / 5 - c by linarith)
  have hprod : (6 : ℝ) / 25 ≤ c * (1 - c) := by nlinarith only [hp]
  have hproduct_sq : (Real.sqrt c * Real.sqrt (1 - c)) ^ 2 = c * (1 - c) := by
    calc
      (Real.sqrt c * Real.sqrt (1 - c)) ^ 2 =
          (Real.sqrt c) ^ 2 * (Real.sqrt (1 - c)) ^ 2 := by ring
      _ = c * (1 - c) := by rw [hx2, hy2]
  have hproduct : (12 : ℝ) / 25 < Real.sqrt c * Real.sqrt (1 - c) := by
    apply nonneg_lt_of_sq_lt (by norm_num) (mul_nonneg hx hy)
    rw [hproduct_sq]
    nlinarith only [hprod]
  apply nonneg_lt_of_sq_lt (by norm_num) (add_nonneg hx hy)
  nlinarith only [hx2, hy2, hproduct]

/-- The polynomial form of the AM-GM estimate, before dividing by `t`.
The variable `r` is later instantiated by `sqrt (1-c)`. -/
theorem cap_amgm_polynomial {c m κ r t : ℝ}
    (hκ : 0 ≤ κ) (hm : κ ≤ m) (hr : r ^ 2 = 1 - c) :
    κ * (2 * r - c) * t ≤ (1 - c) * t ^ 2 + κ * (m - c * t) := by
  have hs := sq_nonneg (r * t - κ)
  have hp := mul_nonneg hκ (sub_nonneg.mpr hm)
  have hscale := congrArg (fun x : ℝ => x * t ^ 2) hr
  nlinarith only [hs, hp, hscale]

theorem cap_amgm_expression {c m κ t : ℝ}
    (hc : c ≤ 1) (hκ : 0 ≤ κ) (hm : κ ≤ m) (ht : 0 < t) :
    κ * (2 * Real.sqrt (1 - c) - c) ≤
      (1 - c) * t + κ * (m / t - c) := by
  have hr := Real.sq_sqrt (show 0 ≤ 1 - c by linarith)
  have hp := cap_amgm_polynomial (t := t) hκ hm hr
  have hid : (1 - c) * t + κ * (m / t - c) =
      ((1 - c) * t ^ 2 + κ * (m - c * t)) / t := by
    field_simp [ne_of_gt ht] <;> ring
  rw [hid]
  exact (le_div_iff₀ ht).2 hp

/-! ## Four region inequalities

These statements are inequalities between explicit real expressions. Their
connection with actual cap areas is supplied by the written geometric proof,
not by a body-level theorem hidden behind an area-bound premise.
-/

theorem region_one_scalar {m c : ℝ}
    (hm₀ : (3 : ℝ) / 5 ≤ m) (hm₁ : m ≤ (5 : ℝ) / 8)
    (hc : c ≤ (1 : ℝ) / 2) :
    5 * m / 6 + 1 / 960 ≤
      (m - 1 / 48) * (1 - 11 * c / 10) + c / 2 := by
  have hcoef : 0 ≤ 11 * (m - 1 / 48) / 10 - 1 / 2 := by linarith
  have hp := mul_nonneg (show 0 ≤ (1 : ℝ) / 2 - c by linarith) hcoef
  nlinarith only [hp, hm₁]

theorem region_two_scalar {m c : ℝ}
    (hm₀ : (5 : ℝ) / 8 ≤ m) (hm₁ : m ≤ (16 : ℝ) / 25)
    (hc : c ≤ (1 : ℝ) / 2) :
    5 * m / 6 + 221 / 192000 ≤
      (m - 1 / 128) * (1 - 11 * c / 10) + c / 2 := by
  have hcoef : 0 ≤ 11 * (m - 1 / 128) / 10 - 1 / 2 := by linarith
  have hp := mul_nonneg (show 0 ≤ (1 : ℝ) / 2 - c by linarith) hcoef
  nlinarith only [hp, hm₁]

theorem region_three_scalar {m c : ℝ}
    (hm : (16 : ℝ) / 25 ≤ m)
    (hc₀ : (2 : ℝ) / 5 ≤ c) (hc₁ : c ≤ (1 : ℝ) / 2) :
    5 * m / 6 + 1 / 150 ≤
      (m - 1 / 25) * (Real.sqrt c + Real.sqrt (1 - c) - 1 / 2) := by
  have hsum := sqrt_sum_lower hc₀ hc₁
  have hp := mul_nonneg (show 0 ≤ m - 1 / 25 by linarith)
    (show 0 ≤ Real.sqrt c + Real.sqrt (1 - c) - (7 : ℝ) / 5 by linarith)
  nlinarith only [hp, hm]

theorem weighted_max {a b c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (1 - c) * a + c * b ≤ max a b := by
  have hleft := mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr hc₁)
  have hright := mul_le_mul_of_nonneg_left (le_max_right a b) hc₀
  nlinarith only [hleft, hright]

theorem region_four_combination (m c : ℝ) :
    (1 - c) * (c / 2) + c * ((m - 1 + (1 + m) * c) / 2) =
      m * c * (1 + c) / 2 := by
  ring

theorem region_four_factor (c : ℝ) :
    1 - 3 * c / 5 + c ^ 2 / 2 - 21 / 25 =
      (2 / 5 - c) * (2 / 5 - c / 2) := by
  ring

/-- The weighted-maximum argument is stronger than the required `5m/6`:
it gives `21m/25` in the final region. -/
theorem region_four_scalar {m c : ℝ}
    (hm : 0 ≤ m) (hc₀ : 0 ≤ c) (hc₁ : c ≤ (2 : ℝ) / 5) :
    21 * m / 25 ≤
      m * (1 - 11 * c / 10) +
        max (c / 2) ((m - 1 + (1 + m) * c) / 2) := by
  have hmax := weighted_max (a := c / 2)
    (b := (m - 1 + (1 + m) * c) / 2) hc₀ (by linarith)
  rw [region_four_combination] at hmax
  have hp := mul_nonneg
    (show 0 ≤ (2 : ℝ) / 5 - c by linarith)
    (show 0 ≤ (2 : ℝ) / 5 - c / 2 by linarith)
  have hscaled := mul_nonneg hm hp
  nlinarith only [hmax, hscaled]

theorem region_four_target {m c : ℝ}
    (hm : 0 ≤ m) (hc₀ : 0 ≤ c) (hc₁ : c ≤ (2 : ℝ) / 5) :
    5 * m / 6 ≤
      m * (1 - 11 * c / 10) +
        max (c / 2) ((m - 1 + (1 + m) * c) / 2) := by
  have h := region_four_scalar hm hc₀ hc₁
  nlinarith only [hm, h]

/-- Scalar use of the four-corner estimate when its product is small.
Neither `A` nor `m` is identified with a geometric quantity in this module. -/
theorem small_product_ratio {A m : ℝ}
    (hA : (1 : ℝ) / 2 ≤ A) (hm : m ≤ (3 : ℝ) / 5) :
    2 * m / A ≤ (12 : ℝ) / 5 := by
  have hApos : 0 < A := by linarith
  apply (div_le_iff₀ hApos).2
  linarith

/-- The final numerical conversion once the scalar area inequality has
been obtained. This is not an enclosing-triangle theorem. -/
theorem cap_area_ratio {A m : ℝ}
    (hA : 0 < A) (harea : 5 * m / 6 ≤ A) :
    2 * m / A ≤ (12 : ℝ) / 5 := by
  apply (div_le_iff₀ hA).2
  linarith

end Linderholm.UnrestrictedCapAlgebra
