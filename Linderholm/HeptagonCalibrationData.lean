/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.BlochResidualIdentification

/-!
# Actual active-phase data for the right-triangle calibration

Every scalar here is evaluated at the actual unique aspect root. The unit
complex numbers are the exact radicals from the feasible B1 construction.
The angle brackets use only the cubic sine estimate and its fifth-order
remainder; the four endpoint calibration tests are rational field-expression
checks justified by the proved interval evaluator. Uncompiled draft.
-/

@[expose] public section
noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Set

namespace Linderholm.HeptagonCalibration

open IntervalCertificate ResidualCoefficients BlochResidualIdentification
open ResidualTrig (phase)

def knot (z : ℝ) : Fin 3 → ℝ :=
  ![heptagonP - HeptagonRight.orientation z,
    HeptagonRight.orientation z - heptagonL,
    3 * heptagonP - HeptagonRight.orientation z - heptagonAlpha z]

def knotUnitExpr : Fin 3 → CExpr :=
  ![angleUnitExpr 1, angleUnitExpr 2, qExpr * (angleUnitExpr 0).conj]

def knotLower : Fin 3 → ℚ := ![10309 / 100000, 12128 / 100000, 15945 / 100000]
def knotUpper : Fin 3 → ℚ := ![10312 / 100000, 12131 / 100000, 15950 / 100000]

def omega (z : ℝ) : ℝ :=
  (-Real.cos (heptagonAlpha z) * Real.sin (knot z 1) +
    Real.sin (heptagonAlpha z) * Real.sin (knot z 0) +
    Real.sin (heptagonL - knot z 2)) / Real.cos heptagonL

def terminal (z : ℝ) : ℝ :=
  (-Real.cos (heptagonAlpha z) * Real.cos (knot z 0) +
    Real.sin (heptagonAlpha z) * Real.cos (knot z 1) +
    Real.cos (knot z 2)) / Real.cos heptagonL

def calibrationFactor (z : ℝ) : ℝ := heptagonArea / (14 * heptagonH z)
def reference (u : ℝ) : ℝ := heptagonCircumradius * Real.cos u - 1 / 2

theorem knot_complement (z : ℝ) :
    knot z 0 + knot z 1 = heptagonL ∧
      heptagonL - knot z 2 = knotAngle z 0 := by
  dsimp [knot, knotAngle]
  rw [← twiceL]
  constructor <;> ring

theorem knotUnit_phase {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    CExpr.value (inputValues z) (knotUnitExpr j) = phase (knot z j) := by
  fin_cases j
  · exact angleUnit_phase hz 1
  · exact angleUnit_phase hz 2
  · change CExpr.value (inputValues z) (qExpr * (angleUnitExpr 0).conj) = _
    rw [CExpr.value_mul, CExpr.value_conj, qExpr_value, angleUnit_phase hz, ← phase_sub]
    congr 1
    change heptagonL - knotAngle z 0 = knot z 2
    have h := (knot_complement z).2
    linarith

theorem knot_real_value {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    Expr.value (inputValues z) (knotUnitExpr j).re = Real.cos (knot z j) :=
  congrArg Complex.re (knotUnit_phase hz j)

theorem knot_imag_value {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    Expr.value (inputValues z) (knotUnitExpr j).im = Real.sin (knot z j) :=
  congrArg Complex.im (knotUnit_phase hz j)

theorem knot_mem_half_cell {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    knot z j ∈ Ioo 0 heptagonL := by
  fin_cases j
  · exact knotAngle_mem_half_cell hz 1
  · exact knotAngle_mem_half_cell hz 2
  · have h := knotAngle_mem_half_cell hz 0
    have he := (knot_complement z).2
    change knot z 2 ∈ Ioo 0 heptagonL
    constructor <;> linarith [h.1, h.2]

theorem angle_checks : ∀ j : Fin 3,
    Expr.safe inputBoxes (knotUnitExpr j).im = true ∧
      knotLower j - knotLower j ^ 3 / 6 + knotLower j ^ 5 / 100 <
        (Expr.bounds inputBoxes (knotUnitExpr j).im).lower ∧
      (Expr.bounds inputBoxes (knotUnitExpr j).im).upper <
        knotUpper j - knotUpper j ^ 3 / 6 := by decide +kernel

theorem knot_bounds {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    (knotLower j : ℝ) < knot z j ∧ knot z j < (knotUpper j : ℝ) := by
  have h := Expr.bounds_sound inputBoxes (inputValues z) (input_values_contained hz)
    (knotUnitExpr j).im (angle_checks j).1
  rw [knot_imag_value hz] at h
  have hlo : (0 : ℝ) ≤ knotLower j := by fin_cases j <;> norm_num [knotLower]
  have hhi : (0 : ℝ) ≤ knotUpper j := by fin_cases j <;> norm_num [knotUpper]
  have hsmall : |(knotLower j : ℝ)| ≤ 1 := by fin_cases j <;> norm_num [knotLower]
  have hsinlo := (abs_le.mp (Real.sin_bound hsmall)).2
  rw [abs_of_nonneg hlo] at hsinlo
  have hsinhi := Real.sin_ge_sub_cube hhi
  have hlo' : (knotLower j : ℝ) - (knotLower j : ℝ) ^ 3 / 6 +
      (knotLower j : ℝ) ^ 5 / 100 < (Expr.bounds inputBoxes (knotUnitExpr j).im).lower := by
    exact_mod_cast (angle_checks j).2.1
  have hhi' : ((Expr.bounds inputBoxes (knotUnitExpr j).im).upper : ℝ) <
      (knotUpper j : ℝ) - (knotUpper j : ℝ) ^ 3 / 6 := by
    exact_mod_cast (angle_checks j).2.2
  have hx := knot_mem_half_cell hz j
  have hdomain : knot z j ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hx.1, Real.pi_pos], hx.2.le.trans heptagonL_lt_pi_div_two.le⟩
  have hlodomain : (knotLower j : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    fin_cases j <;> norm_num [knotLower] <;> constructor <;> linarith [Real.pi_gt_d6]
  have hhidomain : (knotUpper j : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    fin_cases j <;> norm_num [knotUpper] <;> constructor <;> linarith [Real.pi_gt_d6]
  constructor
  · apply (Real.strictMonoOn_sin.lt_iff_lt hlodomain hdomain).mp
    linarith [h.1]
  · apply (Real.strictMonoOn_sin.lt_iff_lt hdomain hhidomain).mp
    linarith [h.2]

theorem knot_order {z : ℝ} (hz : RootSpecification z) :
    0 < knot z 0 ∧ knot z 0 < knot z 1 ∧ knot z 1 < knot z 2 ∧ knot z 2 < heptagonL := by
  have h₀ := knot_bounds hz 0
  have h₁ := knot_bounds hz 1
  have h₂ := knot_bounds hz 2
  norm_num [knotLower, knotUpper] at h₀ h₁ h₂
  exact ⟨by linarith, by linarith, by linarith, (knot_mem_half_cell hz 2).2⟩

def areaExpr : Expr := (Expr.var 0 - 7 * Expr.var 1 / Expr.var 2) / 2
def hExpr : Expr := (Expr.var 4 + Expr.var 3 - Expr.var 5) / Expr.var 4
def factorExpr : Expr := areaExpr / (14 * hExpr)
def omegaExpr : Expr :=
  (-(alphaUnitExpr.re) * (knotUnitExpr 1).im +
    alphaUnitExpr.im * (knotUnitExpr 0).im + (angleUnitExpr 0).im) / Expr.var 2
def terminalExpr : Expr :=
  (-(alphaUnitExpr.re) * (knotUnitExpr 0).re +
    alphaUnitExpr.im * (knotUnitExpr 1).re + (knotUnitExpr 2).re) / Expr.var 2

def scalarExpr : Fin 5 → Expr :=
  ![alphaUnitExpr.re, alphaUnitExpr.im, omegaExpr, terminalExpr, factorExpr]
def scalarValue (z : ℝ) : Fin 5 → ℝ :=
  ![Real.cos (heptagonAlpha z), Real.sin (heptagonAlpha z),
    omega z, terminal z, calibrationFactor z]
def scalarBox : Fin 5 → Interval :=
  ![⟨0, 667 / 1000⟩, ⟨0, 746 / 1000⟩, ⟨624 / 10000, 63 / 1000⟩,
    ⟨1, 1092 / 1000⟩, ⟨459 / 10000, 46 / 1000⟩]

theorem alpha_real_value (z : ℝ) :
    Expr.value (inputValues z) alphaUnitExpr.re = Real.cos (heptagonAlpha z) :=
  congrArg Complex.re (alphaUnit_phase z)
theorem alpha_imag_value (z : ℝ) :
    Expr.value (inputValues z) alphaUnitExpr.im = Real.sin (heptagonAlpha z) :=
  congrArg Complex.im (alphaUnit_phase z)

theorem factorExpr_value (z : ℝ) :
    Expr.value (inputValues z) factorExpr = calibrationFactor z := by
  simp [factorExpr, areaExpr, hExpr, Expr.value, inputValues, calibrationFactor,
    heptagonArea, heptagonH, HeptagonRoot.U, HeptagonRoot.V, Real.tan_eq_sin_div_cos]
  <;> ring

private theorem value_neg_expr (v : Fin 7 → ℝ) (a : Expr) :
    Expr.value v (-a) = -Expr.value v a := rfl

theorem scalarExpr_value {z : ℝ} (hz : RootSpecification z) (j : Fin 5) :
    Expr.value (inputValues z) (scalarExpr j) = scalarValue z j := by
  fin_cases j
  · exact alpha_real_value z
  · exact alpha_imag_value z
  · change Expr.value (inputValues z) omegaExpr = omega z
    have h := congrArg Complex.im (angleUnit_phase hz 0)
    change Expr.value (inputValues z) (angleUnitExpr 0).im = Real.sin (knotAngle z 0) at h
    simp only [omegaExpr, Expr.value_div, Expr.value_add, Expr.value_mul, value_neg_expr,
      alpha_real_value, alpha_imag_value, knot_imag_value hz, h, omega, (knot_complement z).2]
    simp [Expr.value, inputValues]
  · change Expr.value (inputValues z) terminalExpr = terminal z
    simp only [terminalExpr, Expr.value_div, Expr.value_add, Expr.value_mul, value_neg_expr,
      alpha_real_value, alpha_imag_value, knot_real_value hz, terminal]
    simp [Expr.value, inputValues]
  · exact factorExpr_value z

theorem scalar_checks : ∀ j : Fin 5,
    Expr.safe inputBoxes (scalarExpr j) = true ∧
      (scalarBox j).lower < (Expr.bounds inputBoxes (scalarExpr j)).lower ∧
      (Expr.bounds inputBoxes (scalarExpr j)).upper < (scalarBox j).upper := by decide +kernel

theorem scalar_bounds {z : ℝ} (hz : RootSpecification z) (j : Fin 5) :
    ((scalarBox j).lower : ℝ) < scalarValue z j ∧
      scalarValue z j < ((scalarBox j).upper : ℝ) := by
  have h := Expr.bounds_sound inputBoxes (inputValues z) (input_values_contained hz)
    (scalarExpr j) (scalar_checks j).1
  rw [scalarExpr_value hz] at h
  exact ⟨lt_of_lt_of_le (by exact_mod_cast (scalar_checks j).2.1) h.1,
    lt_of_le_of_lt h.2 (by exact_mod_cast (scalar_checks j).2.2)⟩

theorem cos_alpha_bounds {z : ℝ} (hz : RootSpecification z) :
    0 < Real.cos (heptagonAlpha z) ∧ Real.cos (heptagonAlpha z) < 667 / 1000 := by
  simpa [scalarValue, scalarBox] using scalar_bounds hz 0
theorem sin_alpha_bounds {z : ℝ} (hz : RootSpecification z) :
    0 < Real.sin (heptagonAlpha z) ∧ Real.sin (heptagonAlpha z) < 746 / 1000 := by
  simpa [scalarValue, scalarBox] using scalar_bounds hz 1
theorem omega_bounds {z : ℝ} (hz : RootSpecification z) :
    (624 / 10000 : ℝ) < omega z ∧ omega z < 63 / 1000 := by
  simpa [scalarValue, scalarBox] using scalar_bounds hz 2
theorem terminal_bounds {z : ℝ} (hz : RootSpecification z) :
    (1 : ℝ) < terminal z ∧ terminal z < 1092 / 1000 := by
  simpa [scalarValue, scalarBox] using scalar_bounds hz 3
theorem factor_bounds {z : ℝ} (hz : RootSpecification z) :
    (459 / 10000 : ℝ) < calibrationFactor z ∧ calibrationFactor z < 46 / 1000 := by
  simpa [scalarValue, scalarBox] using scalar_bounds hz 4

theorem lambda_lower {z : ℝ} (hz : RootSpecification z) :
    (32 / 25 : ℝ) < 2 * heptagonArea / heptagonH z := by
  have he : 2 * heptagonArea / heptagonH z = 28 * calibrationFactor z := by
    unfold calibrationFactor
    field_simp [ne_of_gt (heptagonH_pos hz.pos)]
    <;> ring
  rw [he]
  linarith [(factor_bounds hz).1]

def endpoint (z : ℝ) : Fin 4 → ℝ := ![0, knot z 0, knot z 1, knot z 2]
def endpointLower : Fin 4 → ℚ := ![0, knotLower 0, knotLower 1, knotLower 2]
def endpointCosExpr : Fin 4 → Expr :=
  ![1, (knotUnitExpr 0).re, (knotUnitExpr 1).re, (knotUnitExpr 2).re]
def endpointW (z : ℝ) : Fin 4 → ℝ :=
  ![omega z, omega z * Real.cos (knot z 0),
    omega z * Real.cos (knot z 1) +
      Real.cos (heptagonAlpha z) * Real.sin (knot z 1 - knot z 0),
    terminal z * Real.sin (heptagonL - knot z 2)]
def endpointWExpr : Fin 4 → Expr :=
  ![omegaExpr, omegaExpr * (knotUnitExpr 0).re,
    omegaExpr * (knotUnitExpr 1).re + alphaUnitExpr.re *
      (knotUnitExpr 1 * (knotUnitExpr 0).conj).im,
    terminalExpr * (angleUnitExpr 0).im]
def endpointGapExpr (j : Fin 4) : Expr :=
  endpointCosExpr j / (2 * Expr.var 2) - 1 / 2 - factorExpr * endpointWExpr j -
    Expr.const (11 / 250) * (Expr.var 0 / 14 - Expr.const (endpointLower j))

theorem endpointWExpr_value {z : ℝ} (hz : RootSpecification z) (j : Fin 4) :
    Expr.value (inputValues z) (endpointWExpr j) = endpointW z j := by
  have hω : Expr.value (inputValues z) omegaExpr = omega z := scalarExpr_value hz 2
  have hD : Expr.value (inputValues z) terminalExpr = terminal z := scalarExpr_value hz 3
  have hk : Expr.value (inputValues z) (angleUnitExpr 0).im =
      Real.sin (heptagonL - knot z 2) := by
    rw [(knot_complement z).2]
    exact congrArg Complex.im (angleUnit_phase hz 0)
  have hdiff : Expr.value (inputValues z) (knotUnitExpr 1 * (knotUnitExpr 0).conj).im =
      Real.sin (knot z 1 - knot z 0) := by
    have h := CExpr.value_mul (inputValues z) (knotUnitExpr 1) (knotUnitExpr 0).conj
    rw [CExpr.value_conj, knotUnit_phase hz, knotUnit_phase hz, ← phase_sub] at h
    exact congrArg Complex.im h
  fin_cases j <;>
    simp [endpointWExpr, endpointW, hω, hD, hk, hdiff,
      knot_real_value hz, alpha_real_value]

theorem endpointGapExpr_value {z : ℝ} (hz : RootSpecification z) (j : Fin 4) :
    Expr.value (inputValues z) (endpointGapExpr j) =
      reference (endpoint z j) - calibrationFactor z * endpointW z j -
        (11 / 250 : ℝ) * (heptagonL - endpointLower j) := by
  have hcos : Expr.value (inputValues z) (endpointCosExpr j) = Real.cos (endpoint z j) := by
    fin_cases j <;> simp [endpointCosExpr, endpoint, Expr.value, knot_real_value hz]
  simp only [endpointGapExpr, Expr.value_sub, Expr.value_div, Expr.value_mul,
    factorExpr_value, endpointWExpr_value hz, hcos]
  norm_num [Expr.value]
  simp [inputValues, reference, heptagonCircumradius, heptagonL]
  <;> ring

theorem endpoint_checks : ∀ j : Fin 4,
    Expr.safe inputBoxes (endpointGapExpr j) = true ∧
      0 < (Expr.bounds inputBoxes (endpointGapExpr j)).lower := by decide +kernel

/-- Four strict inequalities at the actual active switches, rather than
assumptions about a numerical calibration table. -/
theorem endpoint_calibration {z : ℝ} (hz : RootSpecification z) (j : Fin 4) :
    (11 / 250 : ℝ) * (heptagonL - endpoint z j) <
      reference (endpoint z j) - calibrationFactor z * endpointW z j := by
  have h := Expr.bounds_sound inputBoxes (inputValues z) (input_values_contained hz)
    (endpointGapExpr j) (endpoint_checks j).1
  have hp : 0 < Expr.value (inputValues z) (endpointGapExpr j) :=
    lt_of_lt_of_le (by exact_mod_cast (endpoint_checks j).2) h.1
  rw [endpointGapExpr_value hz] at hp
  have hlow : (endpointLower j : ℝ) ≤ endpoint z j := by
    fin_cases j
    · simp [endpointLower, endpoint]
    · exact (knot_bounds hz 0).1.le
    · exact (knot_bounds hz 1).1.le
    · exact (knot_bounds hz 2).1.le
  linarith

end Linderholm.HeptagonCalibration
