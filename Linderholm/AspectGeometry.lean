/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.Geometry

/-!
# Exact aspect geometry and denominator control

This file proves the elementary trigonometric identities
and all denominator signs needed to interpret the stationarity equation.
It also relates that equation to the derivative of the exact proposed
heptagon enclosure profile. It does not assert that the profile has been
identified with the minimum geometric enclosure area.

Root existence, uniqueness, and global minimality remain separate obligations.
-/

@[expose] public section
noncomputable section

namespace Linderholm

theorem heptagonL_pos : 0 < heptagonL := by
  unfold heptagonL
  positivity

theorem heptagonL_lt_pi_div_two : heptagonL < Real.pi / 2 := by
  unfold heptagonL
  linarith [Real.pi_pos]

theorem heptagon_sin_pos : 0 < Real.sin heptagonL := by
  apply Real.sin_pos_of_pos_of_lt_pi heptagonL_pos
  unfold heptagonL
  linarith [Real.pi_pos]

theorem heptagon_sin_lt_half : Real.sin heptagonL < (1 / 2 : ℝ) := by
  have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (x := heptagonL) (y := Real.pi / 6)
    (by unfold heptagonL; linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
    (by unfold heptagonL; linarith [Real.pi_pos])
  simpa only [Real.sin_pi_div_six] using h

theorem heptagon_cos_pos : 0 < Real.cos heptagonL := by
  linarith [heptagon_cos_gt_half]

theorem heptagonD_pos : 0 < heptagonD := by
  have hs : 0 < Real.sin (2 * heptagonP) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold heptagonP
      positivity
    · unfold heptagonP
      linarith [Real.pi_pos]
  unfold heptagonD
  exact mul_pos (mul_pos (by norm_num) heptagon_sin_pos) hs

theorem heptagonE_pos : 0 < heptagonE := by
  have hc : 0 < Real.cos (2 * heptagonP) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> unfold heptagonP <;> linarith [Real.pi_pos]
  unfold heptagonE
  exact mul_pos (mul_pos (by norm_num) heptagon_sin_pos) hc

/-- The second radical's two fixed components have exactly the required length. -/
theorem heptagonDE_identity :
    heptagonD ^ 2 + heptagonE ^ 2 = heptagonA₇ := by
  calc
    heptagonD ^ 2 + heptagonE ^ 2 =
        4 * Real.sin heptagonL ^ 2 *
          (Real.sin (2 * heptagonP) ^ 2 + Real.cos (2 * heptagonP) ^ 2) := by
      unfold heptagonD heptagonE
      ring
    _ = heptagonA₇ := by
      rw [Real.sin_sq_add_cos_sq]
      unfold heptagonA₇
      ring

theorem heptagonA₇_pos : 0 < heptagonA₇ := by
  unfold heptagonA₇
  exact mul_pos (by norm_num) (sq_pos_of_pos heptagon_sin_pos)

theorem heptagonA₇_lt_one : heptagonA₇ < 1 := by
  have hprod : 0 < ((1 / 2 : ℝ) - Real.sin heptagonL) *
      ((1 / 2 : ℝ) + Real.sin heptagonL) :=
    mul_pos (sub_pos.mpr heptagon_sin_lt_half) (by linarith [heptagon_sin_pos])
  unfold heptagonA₇
  nlinarith

theorem heptagonD_lt_one : heptagonD < 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.sin_le_one (2 * heptagonP))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) heptagon_sin_pos.le)
  unfold heptagonD
  nlinarith [heptagon_sin_lt_half]

theorem heptagon_radicand_eq (z : ℝ) :
    z ^ 2 - 2 * heptagonD * z + heptagonA₇ =
      (z - heptagonD) ^ 2 + heptagonE ^ 2 := by
  nlinarith [heptagonDE_identity]

/-- The second radical is positive for every real aspect parameter. -/
theorem heptagon_radicand_pos (z : ℝ) :
    0 < z ^ 2 - 2 * heptagonD * z + heptagonA₇ := by
  rw [heptagon_radicand_eq]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos heptagonE_pos)

theorem heptagon_second_sqrt_pos (z : ℝ) :
    0 < Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇) :=
  Real.sqrt_pos.2 (heptagon_radicand_pos z)

/-- No numerical estimate for pi is needed to prove positivity of A7. -/
theorem heptagonArea_pos : 0 < heptagonArea := by
  have hs : Real.sin heptagonL ≤ heptagonL :=
    Real.sin_le heptagonL_pos.le
  have hp : heptagonL < 2 * heptagonL * Real.cos heptagonL := by
    have h := mul_pos heptagonL_pos (sub_pos.mpr heptagon_cos_gt_half)
    nlinarith
  have ht : Real.tan heptagonL < 2 * heptagonL := by
    rw [Real.tan_eq_sin_div_cos]
    exact (div_lt_iff₀ heptagon_cos_pos).2 (hs.trans_lt hp)
  unfold heptagonArea heptagonL
  unfold heptagonL at ht
  linarith

theorem heptagonArea_lt_diskArea : heptagonArea < Real.pi / 4 := by
  have ht := Real.lt_tan heptagonL_pos heptagonL_lt_pi_div_two
  unfold heptagonArea heptagonL
  unfold heptagonL at ht
  linarith

/-- The angle factor becomes rational in the leg-ratio parameter. -/
theorem heptagonS_formula (z : ℝ) :
    heptagonS z = 2 * z / (1 + z ^ 2) := by
  unfold heptagonS heptagonAlpha
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hn : Real.sqrt (1 + z ^ 2) ≠ 0 :=
    ne_of_gt (aspect_denominator_pos z)
  calc
    _ = 2 * z / Real.sqrt (1 + z ^ 2) ^ 2 := by
      field_simp [hn] <;> ring
    _ = 2 * z / (1 + z ^ 2) := by
      rw [Real.sq_sqrt (by nlinarith [sq_nonneg z])]

theorem heptagonS_pos {z : ℝ} (hz : 0 < z) : 0 < heptagonS z := by
  rw [heptagonS_formula]
  apply div_pos (by positivity)
  nlinarith [sq_nonneg z]

/-- The unnormalized supporting-triangle numerator. -/
def heptagonNumerator (z : ℝ) : ℝ :=
  Real.sqrt (1 + z ^ 2) + z -
    Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇)

theorem heptagonNumerator_pos {z : ℝ} (hz : 0 < z) :
    0 < heptagonNumerator z := by
  have hrad : z ^ 2 - 2 * heptagonD * z + heptagonA₇ < 1 + z ^ 2 := by
    have hdz := mul_pos heptagonD_pos hz
    nlinarith [heptagonA₇_lt_one]
  have hq₁ := Real.sq_sqrt (show 0 ≤ 1 + z ^ 2 by nlinarith [sq_nonneg z])
  have hq₂ := Real.sq_sqrt (heptagon_radicand_pos z).le
  have hsqrt :
      Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇) <
        Real.sqrt (1 + z ^ 2) := by
    nlinarith [Real.sqrt_nonneg (1 + z ^ 2),
      Real.sqrt_nonneg (z ^ 2 - 2 * heptagonD * z + heptagonA₇)]
  unfold heptagonNumerator
  linarith

theorem heptagonH_pos {z : ℝ} (hz : 0 < z) : 0 < heptagonH z := by
  exact div_pos (heptagonNumerator_pos hz) (aspect_denominator_pos z)

theorem rightConstantAt_pos {z : ℝ} (hz : 0 < z) :
    0 < rightConstantAt z := by
  unfold rightConstantAt
  exact div_pos (sq_pos_of_pos (heptagonH_pos hz))
    (mul_pos heptagonArea_pos (heptagonS_pos hz))

/-- A fully rationalized denominator for the exact aspect profile. -/
theorem rightConstantAt_formula (z : ℝ) :
    rightConstantAt z =
      heptagonNumerator z ^ 2 / (2 * heptagonArea * z) := by
  by_cases hz : z = 0
  · simp [hz, rightConstantAt, heptagonS, heptagonAlpha]
  · have hq : 1 + z ^ 2 ≠ 0 := by nlinarith [sq_nonneg z]
    have hA : heptagonArea ≠ 0 := ne_of_gt heptagonArea_pos
    unfold rightConstantAt heptagonH heptagonNumerator
    rw [div_pow, Real.sq_sqrt (by nlinarith [sq_nonneg z]), heptagonS_formula]
    field_simp [hz, hq, hA] <;> ring

def heptagonNumeratorDerivative (z : ℝ) : ℝ :=
  z / Real.sqrt (1 + z ^ 2) + 1 -
    (z - heptagonD) /
      Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇)

theorem hasDerivAt_heptagonNumerator (z : ℝ) :
    HasDerivAt heptagonNumerator (heptagonNumeratorDerivative z) z := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_id z).fun_pow 2
  have hfirst : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * z) z := by
    exact hpow.const_add 1
  have hlinear : HasDerivAt (fun t : ℝ => 2 * heptagonD * t)
      (2 * heptagonD) z := by
    simpa using HasDerivAt.const_mul (2 * heptagonD) (hasDerivAt_id z)
  have hsecond : HasDerivAt
      (fun t : ℝ => t ^ 2 - 2 * heptagonD * t + heptagonA₇)
      (2 * z - 2 * heptagonD) z := by
    exact (hpow.fun_sub hlinear).add_const heptagonA₇
  have hfirstRoot : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2))
      (z / Real.sqrt (1 + z ^ 2)) z := by
    convert hfirst.sqrt (show 1 + z ^ 2 ≠ 0 by nlinarith [sq_nonneg z]) using 1
    field_simp [ne_of_gt (aspect_denominator_pos z)] <;> ring
  have hsecondRoot : HasDerivAt
      (fun t : ℝ => Real.sqrt (t ^ 2 - 2 * heptagonD * t + heptagonA₇))
      ((z - heptagonD) /
        Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇)) z := by
    convert hsecond.sqrt (ne_of_gt (heptagon_radicand_pos z)) using 1
    field_simp [ne_of_gt (heptagon_second_sqrt_pos z)] <;> ring
  exact (hfirstRoot.fun_add (hasDerivAt_id z)).fun_sub hsecondRoot

/-- The displayed root equation is exactly the numerator of the derivative
after the positive factors have been removed. -/
theorem aspectStationarity_identity (z : ℝ) :
    2 * z * heptagonNumeratorDerivative z - heptagonNumerator z =
      aspectStationarity z := by
  have h₁ : Real.sqrt (1 + z ^ 2) ≠ 0 :=
    ne_of_gt (aspect_denominator_pos z)
  have h₂ :
      Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇) ≠ 0 :=
    ne_of_gt (heptagon_second_sqrt_pos z)
  calc
    _ = z + (2 * z ^ 2 - Real.sqrt (1 + z ^ 2) ^ 2) /
          Real.sqrt (1 + z ^ 2) -
        (2 * z * (z - heptagonD) -
          Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇) ^ 2) /
          Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇) := by
      unfold heptagonNumeratorDerivative heptagonNumerator
      generalize Real.sqrt (1 + z ^ 2) = u at h₁ ⊢
      generalize Real.sqrt (z ^ 2 - 2 * heptagonD * z + heptagonA₇) = v at h₂ ⊢
      field_simp [h₁, h₂]
      ring
    _ = aspectStationarity z := by
      rw [Real.sq_sqrt (by nlinarith [sq_nonneg z]),
        Real.sq_sqrt (heptagon_radicand_pos z).le]
      unfold aspectStationarity
      ring

theorem hasDerivAt_rightConstantAt {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt rightConstantAt
      (heptagonNumerator z * aspectStationarity z /
        (2 * heptagonArea * z ^ 2)) z := by
  have hfun : rightConstantAt =
      (fun t : ℝ => heptagonNumerator t ^ 2 / (2 * heptagonArea * t)) := by
    funext t
    exact rightConstantAt_formula t
  rw [hfun]
  have hnum := (hasDerivAt_heptagonNumerator z).fun_pow 2
  have hden : HasDerivAt (fun t : ℝ => 2 * heptagonArea * t)
      (2 * heptagonArea) z := by
    simpa using HasDerivAt.const_mul (2 * heptagonArea) (hasDerivAt_id z)
  have hn : 2 * heptagonArea * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt heptagonArea_pos)) hz
  convert hnum.fun_div hden hn using 1
  rw [← aspectStationarity_identity z]
  field_simp [hz, ne_of_gt heptagonArea_pos] <;> ring

/-- Each specified root really is a stationary point of the explicit profile. -/
theorem RootSpecification.stationary {z : ℝ} (hz : RootSpecification z) :
    HasDerivAt rightConstantAt 0 z := by
  have hd := hasDerivAt_rightConstantAt (ne_of_gt hz.pos)
  simpa only [hz.2.2, mul_zero, zero_div] using hd

theorem RootSpecification.deriv_eq_zero {z : ℝ} (hz : RootSpecification z) :
    deriv rightConstantAt z = 0 :=
  hz.stationary.deriv

theorem RootSpecification.constant_pos {z : ℝ} (hz : RootSpecification z) :
    0 < rightConstantAt z :=
  rightConstantAt_pos hz.pos

end Linderholm
