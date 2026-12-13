/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonEnclosures

/-! # Exact scalar comparisons for the heptagon's isosceles maximum

The handful of strict comparisons used in the two-piece maximization are
proved from genuine trigonometric inputs, using rational square comparisons.

-/

@[expose] public section
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Linderholm.IntervalCertificate

namespace Linderholm.HeptagonIsosceles

def s : ℝ := Real.sqrt 2
def c : ℝ := Real.cos (heptagonL / 2)
def b : ℝ := Real.sin (heptagonL / 2)
def u : ℝ := s - 2 * Real.sin heptagonL * b
def v : ℝ := 2 * Real.cos heptagonL * b
def amplitude : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
def d₀ : ℝ := 1 - 1 / s + heptagonCircumradius * (s - 2 * c)
def peak : ℝ := heptagonCircumradius * amplitude - 1 / s
def junction : ℝ := heptagonCircumradius * (s - 2 * c) * c + 1 - 1 / s

theorem s_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
theorem s_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem inv_s : 1 / s = s / 2 := by
  field_simp [ne_of_gt s_pos]
  nlinarith [s_sq]
theorem b_pos : 0 < b := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · dsimp [heptagonL]; positivity
  · dsimp [heptagonL]; linarith [Real.pi_pos]
theorem c_pos : 0 < c := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> dsimp [heptagonL] <;> linarith [Real.pi_pos]
theorem half_circle : b ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
theorem half_sin : Real.sin heptagonL = 2 * b * c := by
  rw [show heptagonL = 2 * (heptagonL / 2) by ring, Real.sin_two_mul]
  rfl
theorem half_cos : Real.cos heptagonL = 2 * c ^ 2 - 1 := by
  rw [show heptagonL = 2 * (heptagonL / 2) by ring, Real.cos_two_mul]
  rfl

def bBox : Interval :=
  ⟨11196447610330785846 / 10 ^ 20, 11196447610330785849 / 10 ^ 20⟩
def cBox : Interval :=
  ⟨99371220989324258353 / 10 ^ 20, 99371220989324258354 / 10 ^ 20⟩
def amplitudeBox : Interval := ⟨13817405 / 10 ^ 7, 13817406 / 10 ^ 7⟩
def halfMinusBox : Interval :=
  ⟨(1 - HeptagonEnclosures.cosBox.upper) / 2,
    (1 - HeptagonEnclosures.cosBox.lower) / 2⟩
def halfPlusBox : Interval :=
  ⟨(1 + HeptagonEnclosures.cosBox.lower) / 2,
    (1 + HeptagonEnclosures.cosBox.upper) / 2⟩

theorem half_checks :
    0 ≤ bBox.lower ∧ 0 ≤ bBox.upper ∧
    bBox.lower ^ 2 ≤ halfMinusBox.lower ∧ halfMinusBox.upper ≤ bBox.upper ^ 2 ∧
    0 ≤ cBox.lower ∧ 0 ≤ cBox.upper ∧
    cBox.lower ^ 2 ≤ halfPlusBox.lower ∧ halfPlusBox.upper ≤ cBox.upper ^ 2 := by
  decide +kernel

theorem b_contains : bBox.Contains b := by
  have hc := HeptagonEnclosures.cos_contains
  have hrad : halfMinusBox.Contains ((1 - Real.cos heptagonL) / 2) := by
    constructor <;> norm_num [halfMinusBox] <;> linarith [hc.1, hc.2]
  obtain ⟨hl, hu, hls, hus, _⟩ := half_checks
  have h := HeptagonEnclosures.sqrt_contains hrad hl hu hls hus
  have hs : b ^ 2 = (1 - Real.cos heptagonL) / 2 := by
    nlinarith [half_circle, half_cos]
  have he : Real.sqrt ((1 - Real.cos heptagonL) / 2) = b := by
    rw [← hs, Real.sqrt_sq_eq_abs, abs_of_pos b_pos]
  rwa [he] at h

theorem c_contains : cBox.Contains c := by
  have hc := HeptagonEnclosures.cos_contains
  have hrad : halfPlusBox.Contains ((1 + Real.cos heptagonL) / 2) := by
    constructor <;> norm_num [halfPlusBox] <;> linarith [hc.1, hc.2]
  obtain ⟨_, _, _, _, hl, hu, hls, hus⟩ := half_checks
  have h := HeptagonEnclosures.sqrt_contains hrad hl hu hls hus
  have hs : c ^ 2 = (1 + Real.cos heptagonL) / 2 := by nlinarith [half_cos]
  have he : Real.sqrt ((1 + Real.cos heptagonL) / 2) = c := by
    rw [← hs, Real.sqrt_sq_eq_abs, abs_of_pos c_pos]
  rwa [he] at h

theorem s_contains : sqrtTwoBox.Contains s := by
  apply HeptagonEnclosures.sqrt_contains (I := Interval.point 2)
    (Interval.point_contains 2) <;> norm_num [sqrtTwoBox, Interval.point]

theorem c_lt_one : c < 1 := by
  have h := c_contains.2
  norm_num [cBox] at h
  linarith

theorem two_c_gt_s : s < 2 * c := by
  have hc := c_contains.1
  have hs := s_contains.2
  norm_num [cBox, sqrtTwoBox] at hc hs
  linarith

theorem sc_gt_one : 1 < s * c := by
  have h := mul_pos s_pos (sub_pos.mpr two_c_gt_s)
  nlinarith [s_sq]

theorem amplitude_sq_expression :
    u ^ 2 + v ^ 2 = 2 + 4 * b ^ 2 - 4 * s * Real.sin heptagonL * b := by
  have hcircle := congrArg (fun q : ℝ => 4 * b ^ 2 * q)
    (Real.sin_sq_add_cos_sq heptagonL)
  unfold u v
  nlinarith [s_sq]

theorem peak_eq_named : peak = heptagonIsoscelesOscillation := by
  unfold peak amplitude
  rw [amplitude_sq_expression]
  unfold heptagonIsoscelesOscillation heptagonCircumradius s b
  ring

def uExpr : Expr := Expr.var 4 - 2 * Expr.var 0 * Expr.var 2
def vExpr : Expr := 2 * Expr.var 1 * Expr.var 2
def radExpr : Expr := 2 + 4 * Expr.var 2 * Expr.var 2 -
  4 * Expr.var 4 * Expr.var 0 * Expr.var 2
def radiusExpr : Expr := 1 / (2 * Expr.var 1)
def zeroExpr : Expr := 1 - 1 / Expr.var 4 + radiusExpr * (Expr.var 4 - 2 * Expr.var 3)
def peakExpr : Expr := radiusExpr * Expr.var 5 - 1 / Expr.var 4
def junctionExpr : Expr := radiusExpr * (Expr.var 4 - 2 * Expr.var 3) * Expr.var 3 +
  1 - 1 / Expr.var 4

def basicBoxes : Fin 7 → Interval :=
  ![HeptagonEnclosures.sinBox, HeptagonEnclosures.cosBox, bBox, cBox, sqrtTwoBox,
    Interval.point 0, Interval.point 0]
def basicValues : Fin 7 → ℝ := ![Real.sin heptagonL, Real.cos heptagonL, b, c, s, 0, 0]

theorem basic_contained : ∀ i, (basicBoxes i).Contains (basicValues i) := by
  intro i
  fin_cases i
  · exact HeptagonEnclosures.sin_contains
  · exact HeptagonEnclosures.cos_contains
  · exact b_contains
  · exact c_contains
  · exact s_contains
  all_goals simpa [basicBoxes, basicValues] using Interval.point_contains 0

theorem amplitude_checks :
    Expr.safe basicBoxes radExpr = true ∧ 0 ≤ amplitudeBox.lower ∧
    0 ≤ amplitudeBox.upper ∧
    amplitudeBox.lower ^ 2 ≤ (Expr.bounds basicBoxes radExpr).lower ∧
    (Expr.bounds basicBoxes radExpr).upper ≤ amplitudeBox.upper ^ 2 := by
  decide +kernel

theorem amplitude_contains : amplitudeBox.Contains amplitude := by
  have h := Expr.bounds_sound basicBoxes basicValues basic_contained radExpr amplitude_checks.1
  have he : Expr.value basicValues radExpr = u ^ 2 + v ^ 2 := by
    rw [amplitude_sq_expression]
    norm_num [Expr.value, radExpr, basicValues]
    <;> ring
  rw [he] at h
  exact HeptagonEnclosures.sqrt_contains h amplitude_checks.2.1
    amplitude_checks.2.2.1 amplitude_checks.2.2.2.1 amplitude_checks.2.2.2.2

def scalarBoxes : Fin 7 → Interval :=
  ![HeptagonEnclosures.sinBox, HeptagonEnclosures.cosBox, bBox, cBox, sqrtTwoBox,
    amplitudeBox, Interval.point 0]
def scalarValues : Fin 7 → ℝ :=
  ![Real.sin heptagonL, Real.cos heptagonL, b, c, s, amplitude, 0]
def scalarExprs : Fin 5 → Expr := ![uExpr, vExpr, zeroExpr, peakExpr, junctionExpr]
def scalarResults : Fin 5 → ℝ := ![u, v, d₀, peak, junction]

theorem scalar_contained : ∀ i, (scalarBoxes i).Contains (scalarValues i) := by
  intro i
  fin_cases i
  · exact HeptagonEnclosures.sin_contains
  · exact HeptagonEnclosures.cos_contains
  · exact b_contains
  · exact c_contains
  · exact s_contains
  · exact amplitude_contains
  · simpa [scalarBoxes, scalarValues] using Interval.point_contains 0

theorem scalar_values (i : Fin 5) :
    Expr.value scalarValues (scalarExprs i) = scalarResults i := by
  fin_cases i <;>
    norm_num [Expr.value, scalarValues, scalarExprs, scalarResults, uExpr, vExpr,
      zeroExpr, peakExpr, junctionExpr, radiusExpr, u, v, d₀, peak, junction,
      heptagonCircumradius] <;> ring

theorem scalar_checks :
    (∀ i : Fin 5, Expr.safe scalarBoxes (scalarExprs i) = true) ∧
    0 < (Expr.bounds scalarBoxes uExpr).lower ∧
    0 < (Expr.bounds scalarBoxes vExpr).lower ∧
    -(11 / 10000 : ℚ) < (Expr.bounds scalarBoxes zeroExpr).lower ∧
    (Expr.bounds scalarBoxes zeroExpr).upper < 0 ∧
    (3 / 2000 : ℚ) < (Expr.bounds scalarBoxes peakExpr).lower ∧
    (7 / 10000 : ℚ) < (Expr.bounds scalarBoxes junctionExpr).lower := by
  decide +kernel

theorem scalar_bounds (i : Fin 5) :
    (Expr.bounds scalarBoxes (scalarExprs i)).Contains (scalarResults i) := by
  have h := Expr.bounds_sound scalarBoxes scalarValues scalar_contained
    (scalarExprs i) (scalar_checks.1 i)
  simpa only [scalar_values] using h

theorem u_pos : 0 < u := by
  have h := (scalar_bounds 0).1
  have hc : (0 : ℝ) < (Expr.bounds scalarBoxes uExpr).lower := by
    exact_mod_cast scalar_checks.2.1
  exact hc.trans_le h

theorem v_pos : 0 < v := by
  have h := (scalar_bounds 1).1
  have hc : (0 : ℝ) < (Expr.bounds scalarBoxes vExpr).lower := by
    exact_mod_cast scalar_checks.2.2.1
  exact hc.trans_le h

theorem zero_bounds : -(11 / 10000 : ℝ) < d₀ ∧ d₀ < 0 := by
  have h := scalar_bounds 2
  have hl : -(11 / 10000 : ℝ) < (Expr.bounds scalarBoxes zeroExpr).lower := by
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr scalar_checks.2.2.2.1
  have hu : ((Expr.bounds scalarBoxes zeroExpr).upper : ℝ) < 0 := by
    exact_mod_cast scalar_checks.2.2.2.2.1
  exact ⟨hl.trans_le h.1, h.2.trans_lt hu⟩

theorem peak_lower : (3 / 2000 : ℝ) < peak := by
  have h := (scalar_bounds 3).1
  have hc : (3 / 2000 : ℝ) < (Expr.bounds scalarBoxes peakExpr).lower := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr scalar_checks.2.2.2.2.2.1
  exact hc.trans_le h

theorem junction_pos : 0 < junction := by
  have h := (scalar_bounds 4).1
  have hc : (7 / 10000 : ℝ) < (Expr.bounds scalarBoxes junctionExpr).lower := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr scalar_checks.2.2.2.2.2.2
  exact (by norm_num : (0 : ℝ) < 7 / 10000).trans (hc.trans_le h)

theorem zero_gt_neg_peak : -peak < d₀ := by linarith [zero_bounds.1, peak_lower]
theorem peak_pos : 0 < peak := by linarith [peak_lower]

end Linderholm.HeptagonIsosceles
