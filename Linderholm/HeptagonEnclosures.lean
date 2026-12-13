/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonRoot
public import Linderholm.MiddleCertificates

/-!
# Genuine transcendental enclosures for the heptagon

These are enclosures of the actual sine, cosine, and
stationarity root, not assumptions about their rounded approximations.
The only finite computations are rational inequalities proved with ordinary
`decide`. The complex exponential Taylor estimate proves their connection
to the actual trigonometric functions.
-/

@[expose] public section
noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Set
open Linderholm.IntervalCertificate

namespace Linderholm.HeptagonEnclosures

def pi20Box : Interval :=
  ⟨314159265358979323846 / 10 ^ 20, 314159265358979323847 / 10 ^ 20⟩
def sinBox : Interval :=
  ⟨22252093395631440428 / 10 ^ 20, 22252093395631440429 / 10 ^ 20⟩
def cosBox : Interval :=
  ⟨97492791218182360701 / 10 ^ 20, 97492791218182360702 / 10 ^ 20⟩
def rootBox : Interval :=
  ⟨111839772805040713 / 10 ^ 17, 111839772805040714 / 10 ^ 17⟩

theorem pi_contains : pi20Box.Contains Real.pi := by
  constructor <;> dsimp [pi20Box] <;> norm_num <;>
    linarith [Real.pi_gt_d20, Real.pi_lt_d20]

def sinPoly (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
    x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000

def cosPoly (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
    x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200

def expTaylor (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.range 16, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)

theorem expTaylor_re (x : ℝ) : (expTaylor x).re = cosPoly x := by
  norm_num [expTaylor, cosPoly, Finset.sum_range_succ, Nat.factorial,
    pow_succ, Complex.add_re, Complex.mul_re, Complex.mul_im]
  <;> ring

theorem expTaylor_im (x : ℝ) : (expTaylor x).im = sinPoly x := by
  norm_num [expTaylor, sinPoly, Finset.sum_range_succ, Nat.factorial,
    pow_succ, Complex.add_im, Complex.mul_re, Complex.mul_im]
  <;> ring

theorem expTaylor_error {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - expTaylor x‖ ≤
      |x| ^ 16 * ((17 : ℝ) / (20922789888000 * 16)) := by
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound
    (x := (x : ℂ) * Complex.I) (by simpa [hnorm] using hx)
    (n := 16) (by norm_num)
  simpa [expTaylor, hnorm, Nat.factorial, div_eq_mul_inv] using h

theorem sinPoly_error {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - sinPoly x| ≤
      |x| ^ 16 * ((17 : ℝ) / (20922789888000 * 16)) := by
  have h := Complex.abs_im_le_norm
    (Complex.exp ((x : ℂ) * Complex.I) - expTaylor x)
  simpa only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, expTaylor_im]
    using h.trans (expTaylor_error hx)

theorem cosPoly_error {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - cosPoly x| ≤
      |x| ^ 16 * ((17 : ℝ) / (20922789888000 * 16)) := by
  have h := Complex.abs_re_le_norm
    (Complex.exp ((x : ℂ) * Complex.I) - expTaylor x)
  simpa only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, expTaylor_re]
    using h.trans (expTaylor_error hx)

def error : ℚ := 1 / 10 ^ 23

theorem error_at_angle :
    |Real.sin heptagonL - sinPoly heptagonL| ≤ (error : ℝ) ∧
      |Real.cos heptagonL - cosPoly heptagonL| ≤ (error : ℝ) := by
  have hL : |heptagonL| ≤ (225 / 1000 : ℝ) := by
    rw [abs_of_pos heptagonL_pos]
    linarith [HeptagonRoot.angle_bounds.2]
  have hsmall : |heptagonL| ≤ 1 := by linarith
  have hp := pow_le_pow_left₀ (abs_nonneg heptagonL) hL 16
  have he : |heptagonL| ^ 16 * ((17 : ℝ) / (20922789888000 * 16)) ≤
      (error : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hp
      (show (0 : ℝ) ≤ 17 / (20922789888000 * 16) by norm_num)
    norm_num [error] at hm ⊢
    linarith
  exact ⟨(sinPoly_error hsmall).trans he, (cosPoly_error hsmall).trans he⟩

def angleExpr : Expr := Expr.var 0 * Expr.const (1 / 14)
def sinExpr : Expr :=
  let x := angleExpr
  let q := x * x
  x * (1 + q * (Expr.const (-1 / 6) + q * (Expr.const (1 / 120) +
    q * (Expr.const (-1 / 5040) + q * (Expr.const (1 / 362880) +
    q * (Expr.const (-1 / 39916800) + q * (Expr.const (1 / 6227020800) +
    q * Expr.const (-1 / 1307674368000))))))))
def cosExpr : Expr :=
  let x := angleExpr
  let q := x * x
  1 + q * (Expr.const (-1 / 2) + q * (Expr.const (1 / 24) +
    q * (Expr.const (-1 / 720) + q * (Expr.const (1 / 40320) +
    q * (Expr.const (-1 / 3628800) + q * (Expr.const (1 / 479001600) +
    q * Expr.const (-1 / 87178291200)))))))

def piBoxes : Fin 7 → Interval :=
  ![pi20Box, Interval.point 0, Interval.point 0, Interval.point 0,
    Interval.point 0, Interval.point 0, Interval.point 0]
def piValues : Fin 7 → ℝ := ![Real.pi, 0, 0, 0, 0, 0, 0]

theorem pi_values_contained : ∀ i, (piBoxes i).Contains (piValues i) := by
  intro i
  fin_cases i
  · exact pi_contains
  all_goals norm_num [piBoxes, piValues, Interval.point, Interval.Contains]

theorem sinExpr_value : Expr.value piValues sinExpr = sinPoly heptagonL := by
  norm_num [Expr.value, sinExpr, angleExpr, piValues, sinPoly, heptagonL]
  <;> ring

theorem cosExpr_value : Expr.value piValues cosExpr = cosPoly heptagonL := by
  norm_num [Expr.value, cosExpr, angleExpr, piValues, cosPoly, heptagonL]
  <;> ring

/-- The complete rational polynomial enclosure, including Taylor error. -/
theorem trig_checks :
    Expr.safe piBoxes sinExpr = true ∧
    Expr.safe piBoxes cosExpr = true ∧
    sinBox.lower + error ≤ (Expr.bounds piBoxes sinExpr).lower ∧
    (Expr.bounds piBoxes sinExpr).upper + error ≤ sinBox.upper ∧
    cosBox.lower + error ≤ (Expr.bounds piBoxes cosExpr).lower ∧
    (Expr.bounds piBoxes cosExpr).upper + error ≤ cosBox.upper := by
  decide +kernel

theorem sin_contains : sinBox.Contains (Real.sin heptagonL) := by
  have h := Expr.bounds_sound piBoxes piValues pi_values_contained sinExpr trig_checks.1
  rw [sinExpr_value] at h
  have hlo : (sinBox.lower : ℝ) + error ≤ (Expr.bounds piBoxes sinExpr).lower := by
    exact_mod_cast trig_checks.2.2.1
  have hhi : ((Expr.bounds piBoxes sinExpr).upper : ℝ) + error ≤ sinBox.upper := by
    exact_mod_cast trig_checks.2.2.2.1
  obtain ⟨hel, heu⟩ := abs_le.mp error_at_angle.1
  constructor <;> linarith [h.1, h.2]

theorem cos_contains : cosBox.Contains (Real.cos heptagonL) := by
  have h := Expr.bounds_sound piBoxes piValues pi_values_contained cosExpr trig_checks.2.1
  rw [cosExpr_value] at h
  have hlo : (cosBox.lower : ℝ) + error ≤ (Expr.bounds piBoxes cosExpr).lower := by
    exact_mod_cast trig_checks.2.2.2.2.1
  have hhi : ((Expr.bounds piBoxes cosExpr).upper : ℝ) + error ≤ cosBox.upper := by
    exact_mod_cast trig_checks.2.2.2.2.2
  obtain ⟨hel, heu⟩ := abs_le.mp error_at_angle.2
  constructor <;> linarith [h.1, h.2]

/-- Square-root bounds need only explicit rational square comparisons. -/
theorem sqrt_contains {I J : Interval} {x : ℝ} (hx : I.Contains x)
    (hl : 0 ≤ J.lower) (hu : 0 ≤ J.upper)
    (hsₗ : J.lower ^ 2 ≤ I.lower) (hsᵤ : I.upper ≤ J.upper ^ 2) :
    J.Contains (Real.sqrt x) := by
  have hl' : (0 : ℝ) ≤ J.lower := by exact_mod_cast hl
  have hu' : (0 : ℝ) ≤ J.upper := by exact_mod_cast hu
  have hₗ : (J.lower : ℝ) ^ 2 ≤ I.lower := by exact_mod_cast hsₗ
  have hᵤ : (I.upper : ℝ) ≤ (J.upper : ℝ) ^ 2 := by exact_mod_cast hsᵤ
  have hx0 : 0 ≤ x := by nlinarith [hx.1, sq_nonneg (J.lower : ℝ)]
  have hs := Real.sq_sqrt hx0
  constructor <;> nlinarith [hx.1, hx.2, Real.sqrt_nonneg x]

def endpoint : Fin 2 → ℚ := ![rootBox.lower, rootBox.upper]

def uBox : Fin 2 → Interval :=
  ![⟨1500271134864732516605488402831 / 10 ^ 30,
      1500271134864732516605488402832 / 10 ^ 30⟩,
    ⟨1500271134864732524060125781769 / 10 ^ 30,
      1500271134864732524060125781770 / 10 ^ 30⟩]
def vBox : Fin 2 → Interval :=
  ![⟨818894261194085294630799590450 / 10 ^ 30,
      818894261194085294709823005144 / 10 ^ 30⟩,
    ⟨818894261194085304039218005503 / 10 ^ 30,
      818894261194085304118241420197 / 10 ^ 30⟩]

def aExpr : Expr := 4 * Expr.var 1 * Expr.var 1
def dExpr : Expr :=
  8 * Expr.var 1 * Expr.var 1 * Expr.var 2 *
    (2 * Expr.var 2 * Expr.var 2 - 1)
def uSquaredExpr : Expr := 1 + Expr.var 3 * Expr.var 3
def vSquaredExpr : Expr :=
  Expr.var 3 * Expr.var 3 - 2 * dExpr * Expr.var 3 + aExpr
def stationarityExpr : Expr :=
  Expr.var 3 + (Expr.var 3 * Expr.var 3 - 1) / Expr.var 4 -
    (Expr.var 3 * Expr.var 3 - aExpr) / Expr.var 5

def smallBoxes (i : Fin 2) : Fin 7 → Interval :=
  ![pi20Box, sinBox, cosBox, Interval.point (endpoint i),
    Interval.point 0, Interval.point 0, Interval.point 0]
def smallValues (i : Fin 2) : Fin 7 → ℝ :=
  ![Real.pi, Real.sin heptagonL, Real.cos heptagonL, endpoint i, 0, 0, 0]

theorem small_values_contained (i : Fin 2) :
    ∀ j, (smallBoxes i j).Contains (smallValues i j) := by
  intro j
  fin_cases j
  · exact pi_contains
  · exact sin_contains
  · exact cos_contains
  · exact Interval.point_contains _
  all_goals norm_num [smallBoxes, smallValues, Interval.point, Interval.Contains]

theorem uSquared_value (i : Fin 2) :
    Expr.value (smallValues i) uSquaredExpr = 1 + (endpoint i : ℝ) ^ 2 := by
  simp [Expr.value, uSquaredExpr, smallValues, pow_two]

theorem vSquared_value (i : Fin 2) :
    Expr.value (smallValues i) vSquaredExpr =
      (endpoint i : ℝ) ^ 2 - 2 * heptagonD * endpoint i + heptagonA₇ := by
  rw [HeptagonRoot.d_double_angle]
  norm_num [Expr.value, vSquaredExpr, dExpr, aExpr, smallValues, heptagonA₇]
  <;> ring

theorem radical_checks : ∀ i : Fin 2,
    Expr.safe (smallBoxes i) uSquaredExpr = true ∧
    Expr.safe (smallBoxes i) vSquaredExpr = true ∧
    0 ≤ (uBox i).lower ∧ 0 ≤ (uBox i).upper ∧
    (uBox i).lower ^ 2 ≤ (Expr.bounds (smallBoxes i) uSquaredExpr).lower ∧
    (Expr.bounds (smallBoxes i) uSquaredExpr).upper ≤ (uBox i).upper ^ 2 ∧
    0 ≤ (vBox i).lower ∧ 0 ≤ (vBox i).upper ∧
    (vBox i).lower ^ 2 ≤ (Expr.bounds (smallBoxes i) vSquaredExpr).lower ∧
    (Expr.bounds (smallBoxes i) vSquaredExpr).upper ≤ (vBox i).upper ^ 2 := by
  decide +kernel

theorem u_contains (i : Fin 2) :
    (uBox i).Contains (HeptagonRoot.U (endpoint i)) := by
  have h := Expr.bounds_sound (smallBoxes i) (smallValues i)
    (small_values_contained i) uSquaredExpr (radical_checks i).1
  rw [uSquared_value] at h
  obtain ⟨_, _, hl, hu, hls, hus, _⟩ := radical_checks i
  exact sqrt_contains h hl hu hls hus

theorem v_contains (i : Fin 2) :
    (vBox i).Contains (HeptagonRoot.V (endpoint i)) := by
  have h := Expr.bounds_sound (smallBoxes i) (smallValues i)
    (small_values_contained i) vSquaredExpr (radical_checks i).2.1
  rw [vSquared_value] at h
  obtain ⟨_, _, _, _, _, _, hl, hu, hls, hus⟩ := radical_checks i
  exact sqrt_contains h hl hu hls hus

def fullBoxes (i : Fin 2) : Fin 7 → Interval :=
  ![pi20Box, sinBox, cosBox, Interval.point (endpoint i), uBox i, vBox i, Interval.point 0]
def fullValues (i : Fin 2) : Fin 7 → ℝ :=
  ![Real.pi, Real.sin heptagonL, Real.cos heptagonL, endpoint i,
    HeptagonRoot.U (endpoint i), HeptagonRoot.V (endpoint i), 0]

theorem full_values_contained (i : Fin 2) :
    ∀ j, (fullBoxes i j).Contains (fullValues i j) := by
  intro j
  fin_cases j
  · exact pi_contains
  · exact sin_contains
  · exact cos_contains
  · exact Interval.point_contains _
  · exact u_contains i
  · exact v_contains i
  · norm_num [fullBoxes, fullValues, Interval.point, Interval.Contains]

theorem stationarity_value (i : Fin 2) :
    Expr.value (fullValues i) stationarityExpr = aspectStationarity (endpoint i) := by
  norm_num [Expr.value, stationarityExpr, aExpr, fullValues,
    aspectStationarity, HeptagonRoot.U, HeptagonRoot.V, heptagonA₇]
  <;> ring

theorem stationarity_checks :
    (∀ i : Fin 2, Expr.safe (fullBoxes i) stationarityExpr = true) ∧
      (Expr.bounds (fullBoxes 0) stationarityExpr).upper < 0 ∧
      0 < (Expr.bounds (fullBoxes 1) stationarityExpr).lower := by
  decide +kernel

theorem stationarity_contains (i : Fin 2) :
    (Expr.bounds (fullBoxes i) stationarityExpr).Contains (aspectStationarity (endpoint i)) := by
  have h := Expr.bounds_sound (fullBoxes i) (fullValues i)
    (full_values_contained i) stationarityExpr (stationarity_checks.1 i)
  simpa only [stationarity_value] using h

theorem lower_endpoint_neg : aspectStationarity (rootBox.lower : ℝ) < 0 := by
  have h := (stationarity_contains 0).2
  have hc : ((Expr.bounds (fullBoxes 0) stationarityExpr).upper : ℝ) < 0 := by
    exact_mod_cast stationarity_checks.2.1
  exact h.trans_lt hc

theorem upper_endpoint_pos : 0 < aspectStationarity (rootBox.upper : ℝ) := by
  have h := (stationarity_contains 1).1
  have hc : (0 : ℝ) < (Expr.bounds (fullBoxes 1) stationarityExpr).lower := by
    exact_mod_cast stationarity_checks.2.2
  exact hc.trans_le h

end Linderholm.HeptagonEnclosures

namespace Linderholm

theorem RootSpecification.tight_bounds {z : ℝ} (hz : RootSpecification z) :
    (111839772805040713 / 10 ^ 17 : ℝ) < z ∧
      z < (111839772805040714 / 10 ^ 17 : ℝ) := by
  have hleft := HeptagonEnclosures.lower_endpoint_neg
  have hright := HeptagonEnclosures.upper_endpoint_pos
  norm_num [HeptagonEnclosures.rootBox] at hleft hright ⊢
  have hz79 : (79 / 100 : ℝ) ≤ z := by linarith [hz.1]
  constructor
  · by_contra h
    have hh := HeptagonRoot.stationarity_strictMono.monotoneOn hz79
      (by norm_num) (le_of_not_gt h)
    linarith [hz.2.2]
  · by_contra h
    have hh := HeptagonRoot.stationarity_strictMono.monotoneOn
      (by norm_num) hz79 (le_of_not_gt h)
    linarith [hz.2.2]

theorem RootSpecification.enclosed {z : ℝ} (hz : RootSpecification z) :
    HeptagonEnclosures.rootBox.Contains z := by
  obtain ⟨hl, hu⟩ := hz.tight_bounds
  constructor <;> dsimp [HeptagonEnclosures.rootBox] <;> norm_num at * <;> linarith

end Linderholm
