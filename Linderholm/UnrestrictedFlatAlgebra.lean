/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Algebra for prescribed-side and thin-body enclosures

Uncompiled source draft. These are scalar lemmas used in the hand proof in
`docs/unrestricted/prescribed-side-and-flat-limit.md`. The section-function
construction, compactness/attainment theorem, and finite grid approximation
are written geometric results, not formal conclusions of this module.

No geometric area is silently identified with a coordinate expression.
No Lean, Lake, compilation, Comparator, or CI was run.
-/

@[expose] public section
noncomputable section

namespace Linderholm.UnrestrictedFlatAlgebra

/-- The exact trapezoidal area under the broken line through the two
maximizing section widths. -/
theorem broken_line_area (H a b wa wb : ℝ) :
    (b * wb + (a - b) * (wa + wb) + (H - a) * wa) / 2 =
      (a * wb + (H - b) * wa) / 2 := by
  ring

/-- The scalar AM-GM step underlying the product of the two prescribed-side
minimum triangle areas. The area-under-the-graph premise is explicit. -/
theorem section_product_bound {A H a b wa wb : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ H - b)
    (hwa : 0 ≤ wa) (hwb : 0 ≤ wb)
    (harea : a * wb + (H - b) * wa ≤ 2 * A) :
    (a * wa) * ((H - b) * wb) ≤ A ^ 2 := by
  have hx : 0 ≤ a * wb := mul_nonneg ha hwb
  have hy : 0 ≤ (H - b) * wa := mul_nonneg hb hwa
  have hminus : 0 ≤ 2 * A - (a * wb + (H - b) * wa) := by
    linarith
  have hplus : 0 ≤ 2 * A + (a * wb + (H - b) * wa) := by
    positivity
  have hs := mul_nonneg hminus hplus
  have hd := sq_nonneg (a * wb - (H - b) * wa)
  nlinarith only [hs, hd]

theorem one_section_product_le_area {A H a b wa wb : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ H - b)
    (hwa : 0 ≤ wa) (hwb : 0 ≤ wb)
    (harea : a * wb + (H - b) * wa ≤ 2 * A) :
    a * wa ≤ A ∨ (H - b) * wb ≤ A := by
  have hp := section_product_bound hA ha hb hwa hwb harea
  by_contra! h
  have hx : 0 < a * wa := lt_of_le_of_lt hA h.1
  have h₁ := mul_le_mul_of_nonneg_right (le_of_lt h.1) hA
  have h₂ := mul_lt_mul_of_pos_left h.2 hx
  nlinarith only [hp, h₁, h₂]

/-- Relative area of an explicit right triangle containing the triangle
with vertices `(0,0)`, `(δ * ℓ,H)`, `(ℓ,0)`. Set containment is established
separately in the written geometric proof. -/
def rightCoverFactor (δ : ℝ) : ℝ :=
  if 0 ≤ δ then 1 / (1 - δ) else 1 - δ

theorem rightCoverFactor_bound {δ : ℝ} (hδ : |δ| < 1) :
    rightCoverFactor δ ≤ 1 / (1 - |δ|) := by
  by_cases hsign : 0 ≤ δ
  · simp [rightCoverFactor, hsign, abs_of_nonneg hsign]
  · have hn : δ < 0 := lt_of_not_ge hsign
    have habs : |δ| = -δ := abs_of_neg hn
    have hden : 0 < 1 - |δ| := by linarith
    simp only [rightCoverFactor, if_neg hsign]
    apply (le_div_iff₀ hden).2
    rw [habs]
    nlinarith [sq_nonneg δ]

def flatDisplacement (ε B q d : ℝ) : ℝ :=
  ε ^ 2 * B * q / (d ^ 2 + ε ^ 2 * q ^ 2)

theorem flatDisplacement_bound {ε B q d : ℝ}
    (hB₀ : 0 ≤ B) (hB₂ : B ≤ 2) (hq : |q| ≤ 2) (hd : 1 ≤ d) :
    |flatDisplacement ε B q d| ≤ 4 * ε ^ 2 := by
  have hd₂ : 1 ≤ d ^ 2 := by nlinarith
  have hn : 0 ≤ ε ^ 2 * q ^ 2 := mul_nonneg (sq_nonneg ε) (sq_nonneg q)
  have hD : 1 ≤ d ^ 2 + ε ^ 2 * q ^ 2 := by linarith
  have hDpos : 0 < d ^ 2 + ε ^ 2 * q ^ 2 := by linarith
  have hBq : B * |q| ≤ 4 := by
    calc
      B * |q| ≤ 2 * |q| := mul_le_mul_of_nonneg_right hB₂ (abs_nonneg q)
      _ ≤ 4 := by linarith
  have hnum := mul_le_mul_of_nonneg_left hBq (sq_nonneg ε)
  have hscale := mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hD)
  unfold flatDisplacement
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε),
    abs_of_nonneg hB₀, abs_of_pos hDpos]
  apply (div_le_iff₀ hDpos).2
  nlinarith only [hnum, hscale]

theorem thin_cover_factor {ε B q d : ℝ}
    (hB₀ : 0 ≤ B) (hB₂ : B ≤ 2) (hq : |q| ≤ 2) (hd : 1 ≤ d)
    (hsmall : 4 * ε ^ 2 < 1) :
    rightCoverFactor (flatDisplacement ε B q d) ≤
      1 / (1 - 4 * ε ^ 2) := by
  have hδ := flatDisplacement_bound hB₀ hB₂ hq hd
  have hδsmall : |flatDisplacement ε B q d| < 1 := lt_of_le_of_lt hδ hsmall
  have hfirst := rightCoverFactor_bound hδsmall
  have hleft : 0 < 1 - |flatDisplacement ε B q d| := by linarith
  have hright : 0 < 1 - 4 * ε ^ 2 := by linarith
  apply hfirst.trans
  apply (div_le_div_iff₀ hleft hright).2
  linarith

theorem thin_exclusion_threshold {ε : ℝ}
    (hε : 0 ≤ ε) (hεmax : ε ≤ (1 : ℝ) / 18) :
    2 / (1 - 4 * ε ^ 2) ≤ (81 : ℝ) / 40 := by
  have hprod := mul_nonneg
    (show 0 ≤ (1 : ℝ) / 18 - ε by linarith)
    (show 0 ≤ (1 : ℝ) / 18 + ε by linarith)
  have hden : 0 < 1 - 4 * ε ^ 2 := by nlinarith only [hprod]
  apply (div_le_iff₀ hden).2
  nlinarith only [hprod]

theorem refined_witness_exceeds_thin_threshold :
    (81 : ℝ) / 40 < 633277 / 312500 := by
  norm_num

/-- A stronger displacement estimate, with `x = ε²`, `z = |q|`, and
`D = d² + ε² q²` in the geometric application. -/
theorem sharpened_fraction_bound {x B z D : ℝ}
    (hx : 0 ≤ x) (hxmax : x ≤ (1 : ℝ) / 4)
    (hB : 0 ≤ B) (hBmax : B ≤ 2)
    (hz : 0 ≤ z) (hzmax : z ≤ 2)
    (hD : 1 + x * z ^ 2 ≤ D) :
    x * B * z / D ≤ 4 * x / (1 + 4 * x) := by
  have hDpos : 0 < D := by
    have hsq := mul_nonneg hx (sq_nonneg z)
    linarith
  have hother : 0 < 1 + 4 * x := by positivity
  have hxz := mul_le_mul_of_nonneg_left hzmax hx
  have hsmall : 0 ≤ 1 - 2 * x * z := by nlinarith only [hxz, hxmax]
  have hfactor := mul_nonneg (show 0 ≤ 2 - z by linarith) hsmall
  have hscaled := mul_nonneg hx hfactor
  have hBscaled := mul_nonneg (show 0 ≤ 2 - B by linarith)
    (show 0 ≤ x * z * (1 + 4 * x) by positivity)
  have hDscaled := mul_nonneg hx (sub_nonneg.mpr hD)
  apply (div_le_div_iff₀ hDpos hother).2
  nlinarith only [hscaled, hBscaled, hDscaled]

theorem refined_rightCoverFactor {δ x : ℝ} (hx : 0 ≤ x)
    (hδ : |δ| ≤ 4 * x / (1 + 4 * x)) :
    rightCoverFactor δ ≤ 1 + 4 * x := by
  have hden : 0 < 1 + 4 * x := by positivity
  have hfrac : 4 * x / (1 + 4 * x) < 1 := by
    apply (div_lt_iff₀ hden).2
    linarith
  have habs : |δ| < 1 := lt_of_le_of_lt hδ hfrac
  have hmul := (le_div_iff₀ hden).1 hδ
  have hfirst := rightCoverFactor_bound habs
  apply hfirst.trans
  apply (div_le_iff₀ (show 0 < 1 - |δ| by linarith)).2
  nlinarith only [hmul]

theorem refined_thin_exclusion_threshold {ε : ℝ}
    (hε : 0 ≤ ε) (hεmax : ε ≤ (1 : ℝ) / 18) :
    2 * (1 + 4 * ε ^ 2) ≤ (164 : ℝ) / 81 := by
  have hprod := mul_nonneg
    (show 0 ≤ (1 : ℝ) / 18 - ε by linarith)
    (show 0 ≤ (1 : ℝ) / 18 + ε by linarith)
  nlinarith only [hprod]

theorem refined_thin_threshold_lt_previous :
    (164 : ℝ) / 81 < 81 / 40 := by
  norm_num

end Linderholm.UnrestrictedFlatAlgebra
