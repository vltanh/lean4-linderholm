/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.ActualIsoscelesAverage
public import Linderholm.CoarseEnvelope
public import Linderholm.VisibleCoefficients
public import Linderholm.HeptagonIsoscelesScalar

/-!
# Actual constants for isosceles proximity

All decimal-looking bounds in the two proximity steps are rational
consequences of the actual trigonometric constants. The square root in the
heptagon oscillation is enclosed by rational square comparisons. The
calibration lower bound comes from the genuine support average.

-/

@[expose] public section
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Linderholm.IsoscelesProximity

open IntervalCertificate

def pLo : ℝ := 3141592653589 / 10 ^ 12
def pHi : ℝ := 3141592653590 / 10 ^ 12
def sLo : ℝ := 1414213562373 / 10 ^ 12
def sHi : ℝ := 1414213562374 / 10 ^ 12
def betaLo : ℝ := 1 + sLo / 2
def betaHi : ℝ := 1 + sHi / 2
def ratioFloor : ℝ := 1884197 / 10 ^ 6
def gLo : ℝ := 15304867 / 10 ^ 10
def gHi : ℝ := 15304868 / 10 ^ 10
def kHi : ℝ := 372923229 / 10 ^ 9
def kappaHi : ℝ := 23801159 / 10 ^ 9
def mHi : ℝ := 2 / pLo
def energyHi : ℝ := (2 + sHi) / 8
def etaHi : ℝ := pHi * (sHi - 1) / 8
def aHi : ℝ := pHi * energyHi / 448 +
  9 * pHi * JointHarmonic.energyBound / 2240
def calibrationLine (e : ℝ) : ℝ := gLo - kappaHi * e
def calibrationZero : ℝ := gLo / kappaHi

theorem pi_bounds : pLo ≤ Real.pi ∧ Real.pi ≤ pHi := by
  have h := HeptagonEnclosures.pi_contains
  norm_num [HeptagonEnclosures.pi20Box, Interval.Contains, pLo, pHi] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem sqrt_two_bounds : sLo ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ sHi := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> norm_num [sLo, sHi] <;> nlinarith

theorem beta_bounds : betaLo ≤ SupportModel.legMean ∧ SupportModel.legMean ≤ betaHi := by
  unfold betaLo betaHi SupportModel.legMean
  constructor <;> linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]

theorem legMean_eq_beta : SupportModel.legMean = isoscelesBeta := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold SupportModel.legMean isoscelesBeta
  field_simp [hs]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

def tightAmplitudeBox : Interval :=
  ⟨138174050422746 / 10 ^ 14, 138174050422748 / 10 ^ 14⟩

theorem amplitude_checks :
    Expr.safe HeptagonIsosceles.basicBoxes HeptagonIsosceles.radExpr = true ∧
    0 ≤ tightAmplitudeBox.lower ∧ 0 ≤ tightAmplitudeBox.upper ∧
    tightAmplitudeBox.lower ^ 2 ≤
      (Expr.bounds HeptagonIsosceles.basicBoxes HeptagonIsosceles.radExpr).lower ∧
    (Expr.bounds HeptagonIsosceles.basicBoxes HeptagonIsosceles.radExpr).upper ≤
      tightAmplitudeBox.upper ^ 2 := by
  decide +kernel

theorem amplitude_contained : tightAmplitudeBox.Contains HeptagonIsosceles.amplitude := by
  have h := Expr.bounds_sound HeptagonIsosceles.basicBoxes
    HeptagonIsosceles.basicValues HeptagonIsosceles.basic_contained
    HeptagonIsosceles.radExpr amplitude_checks.1
  have he : Expr.value HeptagonIsosceles.basicValues HeptagonIsosceles.radExpr =
      HeptagonIsosceles.u ^ 2 + HeptagonIsosceles.v ^ 2 := by
    rw [HeptagonIsosceles.amplitude_sq_expression]
    norm_num [Expr.value, HeptagonIsosceles.radExpr, HeptagonIsosceles.basicValues]
    <;> ring
  rw [he] at h
  exact HeptagonEnclosures.sqrt_contains h amplitude_checks.2.1
    amplitude_checks.2.2.1 amplitude_checks.2.2.2.1 amplitude_checks.2.2.2.2

def geometricBoxes : Fin 7 → Interval :=
  ![HeptagonEnclosures.sinBox, HeptagonEnclosures.cosBox, HeptagonIsosceles.bBox,
    HeptagonIsosceles.cBox, sqrtTwoBox, tightAmplitudeBox, HeptagonEnclosures.pi20Box]
def geometricValues : Fin 7 → ℝ :=
  ![Real.sin heptagonL, Real.cos heptagonL, HeptagonIsosceles.b,
    HeptagonIsosceles.c, Real.sqrt 2, HeptagonIsosceles.amplitude, Real.pi]
def areaExpr : Expr := (Expr.var 6 - 7 * Expr.var 0 / Expr.var 1) / 2

theorem geometric_contained : ∀ j, (geometricBoxes j).Contains (geometricValues j) := by
  intro j
  fin_cases j
  · exact HeptagonEnclosures.sin_contains
  · exact HeptagonEnclosures.cos_contains
  · exact HeptagonIsosceles.b_contains
  · exact HeptagonIsosceles.c_contains
  · exact HeptagonIsosceles.s_contains
  · exact amplitude_contained
  · exact HeptagonEnclosures.pi_contains

theorem geometry_checks :
    Expr.safe geometricBoxes HeptagonIsosceles.peakExpr = true ∧
    Expr.safe geometricBoxes areaExpr = true ∧
    (15304867 / 10 ^ 10 : ℚ) ≤
      (Expr.bounds geometricBoxes HeptagonIsosceles.peakExpr).lower ∧
    (Expr.bounds geometricBoxes HeptagonIsosceles.peakExpr).upper ≤
      (15304868 / 10 ^ 10 : ℚ) ∧
    (Expr.bounds geometricBoxes areaExpr).upper ≤ (771944167 / 10 ^ 9 : ℚ) := by
  decide +kernel

theorem heptagon_oscillation_bounds :
    gLo ≤ heptagonIsoscelesOscillation ∧ heptagonIsoscelesOscillation ≤ gHi := by
  have h := Expr.bounds_sound geometricBoxes geometricValues geometric_contained
    HeptagonIsosceles.peakExpr geometry_checks.1
  have he : Expr.value geometricValues HeptagonIsosceles.peakExpr =
      heptagonIsoscelesOscillation := by
    rw [← HeptagonIsosceles.peak_eq_named]
    simp [Expr.value, HeptagonIsosceles.peakExpr, HeptagonIsosceles.radiusExpr,
      geometricValues, HeptagonIsosceles.peak, heptagonCircumradius, HeptagonIsosceles.s]
    <;> ring
  rw [he] at h
  have hlo : gLo ≤ (Expr.bounds geometricBoxes HeptagonIsosceles.peakExpr).lower := by
    simpa [gLo] using (Rat.cast_le (K := ℝ)).2 geometry_checks.2.2.1
  have hhi : ((Expr.bounds geometricBoxes HeptagonIsosceles.peakExpr).upper : ℝ) ≤ gHi := by
    simpa [gHi] using (Rat.cast_le (K := ℝ)).2 geometry_checks.2.2.2.1
  exact ⟨hlo.trans h.1, h.2.trans hhi⟩

theorem heptagon_area_upper : heptagonArea ≤ (771944167 / 10 ^ 9 : ℝ) := by
  have h := Expr.bounds_sound geometricBoxes geometricValues geometric_contained
    areaExpr geometry_checks.2.1
  have he : Expr.value geometricValues areaExpr = heptagonArea := by
    simp [areaExpr, Expr.value, geometricValues, heptagonArea, Real.tan_eq_sin_div_cos]
    <;> ring
  rw [he] at h
  exact h.2.trans (by simpa using (Rat.cast_le (K := ℝ)).2 geometry_checks.2.2.2.2)

theorem ratioFloor_pos : 0 < ratioFloor := by norm_num [ratioFloor]

theorem reference_ratio_gt : ratioFloor < isoscelesConstant := by
  have hβ : betaLo ≤ isoscelesBeta := by simpa [← legMean_eq_beta] using beta_bounds.1
  have hleg : betaLo - gHi ≤ isoscelesBeta - heptagonIsoscelesOscillation := by
    linarith [heptagon_oscillation_bounds.2]
  have hsq := Analytic.square_monotone
    (by norm_num [betaLo, sLo, gHi] : 0 ≤ betaLo - gHi) hleg
  have harea := mul_le_mul_of_nonneg_left heptagon_area_upper
    (mul_nonneg (show 0 ≤ (2 : ℝ) by norm_num) ratioFloor_pos.le)
  have hstrict : 2 * ratioFloor * (771944167 / 10 ^ 9) < (betaLo - gHi) ^ 2 := by
    norm_num [ratioFloor, betaLo, sLo, gHi]
  unfold isoscelesConstant
  apply (lt_div_iff₀ (mul_pos (by norm_num) heptagonArea_pos)).mpr
  nlinarith

theorem seventh_upper : 2 / Real.pi ≤ mHi := by
  unfold mHi
  exact div_le_div_of_nonneg_left (by norm_num)
    (by norm_num [pLo]) pi_bounds.1

theorem visible_constant_upper : VisibleCoefficients.visibleConstant ≤ kHi := by
  have hspos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hslo : 0 < sLo := by norm_num [sLo]
  have hlo : pLo * sLo ≤ Real.pi * Real.sqrt 2 :=
    mul_le_mul pi_bounds.1 sqrt_two_bounds.1 hslo.le Real.pi_pos.le
  have hnum : 4 * (Real.sqrt 2 - 1) ≤ 4 * (sHi - 1) := by linarith [sqrt_two_bounds.2]
  have hk : 4 * (sHi - 1) ≤ kHi * (pLo * sLo) := by norm_num [sHi, kHi, pLo, sLo]
  have hden := mul_le_mul_of_nonneg_left hlo (show 0 ≤ kHi by norm_num [kHi])
  unfold VisibleCoefficients.visibleConstant
  apply (div_le_iff₀ (mul_pos Real.pi_pos hspos)).mpr
  linarith

theorem calibration_constant_upper : 3 * Real.pi * Real.sqrt 2 / 560 ≤ kappaHi := by
  have h := mul_le_mul pi_bounds.2 sqrt_two_bounds.2 (Real.sqrt_nonneg 2)
    (by norm_num [pHi] : 0 ≤ pHi)
  have hc : 3 * pHi * sHi / 560 ≤ kappaHi := by norm_num [pHi, sHi, kappaHi]
  nlinarith

theorem calibration_line_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    calibrationLine (ActualRecovery.seventhDefect K) ≤ isoscelesAmplitude K := by
  have h := DihedralAverage.isoscelesAmplitude_lower K hw
  have hm := mul_le_mul_of_nonneg_right calibration_constant_upper
    (ActualRecovery.seventhDefect_nonneg K hw)
  unfold calibrationLine
  linarith [heptagon_oscillation_bounds.1]

theorem calibrationZero_bounds : (7 / 1000 : ℝ) < calibrationZero ∧ calibrationZero < 1 / 10 := by
  norm_num [calibrationZero, gLo, kappaHi]

theorem calibrationLine_zero : calibrationLine calibrationZero = 0 := by
  unfold calibrationLine calibrationZero
  field_simp [show kappaHi ≠ 0 by norm_num [kappaHi]]
  ring

theorem calibrationLine_nonneg {e : ℝ} (he : e ≤ calibrationZero) : 0 ≤ calibrationLine e := by
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ kappaHi by norm_num [kappaHi])
  have hz := calibrationLine_zero
  unfold calibrationLine at *
  linarith

end Linderholm.IsoscelesProximity
