/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonIsosceles
public import Linderholm.HeptagonCalibrationData

/-!
# Exact data for the isosceles active calibration

The active phase is the arctangent of the proved positive harmonic
coefficients. Exact radicals for its unit vector give rational enclosures
for the angles, kernel values, and endpoint values.
-/

@[expose] public section
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Set

namespace Linderholm.HeptagonIsoCalibration

open IntervalCertificate ResidualCoefficients
open HeptagonIsosceles
open ResidualTrig (phase)

def active : ℝ := Real.arctan (v / u)
def node : Fin 3 → ℝ := ![active - heptagonL / 2, active, 3 * heptagonL / 2 - active]
def nodeLower : Fin 3 → ℚ := ![46 / 1000, 158 / 1000, 177 / 1000]
def nodeUpper : Fin 3 → ℚ := ![47 / 1000, 160 / 1000, 179 / 1000]

def H : ℝ := (isoscelesBeta - heptagonIsoscelesOscillation) / Real.sqrt 2
def factor : ℝ := heptagonArea / (14 * H)
def initial : ℝ :=
  (s * Real.sin (heptagonL - active) - Real.sin (heptagonL - node 0) +
    Real.sin (heptagonL - node 2)) / (s * Real.cos heptagonL)
def terminal : ℝ :=
  (s * Real.cos active - Real.cos (node 0) + Real.cos (node 2)) / (s * Real.cos heptagonL)

theorem active_pos : 0 < active := Real.arctan_pos.mpr (div_pos v_pos u_pos)
theorem active_lt_pi_div_two : active < Real.pi / 2 := Real.arctan_lt_pi_div_two _

theorem active_components :
    Real.cos active = u / amplitude ∧ Real.sin active = v / amplitude := by
  have ha : 0 < amplitude := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v, u_pos])
  have hs : Real.sqrt (1 + (v / u) ^ 2) = amplitude / u := by
    have he : 1 + (v / u) ^ 2 = (amplitude / u) ^ 2 := by
      rw [div_pow, div_pow, show amplitude ^ 2 = u ^ 2 + v ^ 2 from Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt u_pos]
      <;> ring
    rw [he, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos ha u_pos)]
  unfold active
  rw [Real.cos_arctan, Real.sin_arctan, hs]
  constructor <;> field_simp [ne_of_gt u_pos, ne_of_gt ha]

def boxes : Fin 7 → Interval :=
  ![HeptagonEnclosures.sinBox, HeptagonEnclosures.cosBox, bBox, cBox, sqrtTwoBox,
    amplitudeBox, HeptagonEnclosures.pi20Box]
def values : Fin 7 → ℝ :=
  ![Real.sin heptagonL, Real.cos heptagonL, b, c, s, amplitude, Real.pi]

theorem values_contained : ∀ i, (boxes i).Contains (values i) := by
  intro i
  fin_cases i
  · exact HeptagonEnclosures.sin_contains
  · exact HeptagonEnclosures.cos_contains
  · exact b_contains
  · exact c_contains
  · exact s_contains
  · exact amplitude_contains
  · exact HeptagonEnclosures.pi_contains

def halfUnit : CExpr := ⟨Expr.var 3, Expr.var 2⟩
def fullUnit : CExpr := ⟨Expr.var 1, Expr.var 0⟩
def activeUnit : CExpr := (⟨uExpr, vExpr⟩ : CExpr) / CExpr.real (Expr.var 5)
def nodeUnit : Fin 3 → CExpr :=
  ![activeUnit * halfUnit.conj, activeUnit, halfUnit.powExpr 3 * activeUnit.conj]

theorem halfUnit_phase : CExpr.value values halfUnit = phase (heptagonL / 2) := rfl
theorem fullUnit_phase : CExpr.value values fullUnit = phase heptagonL := rfl

theorem activeUnit_phase : CExpr.value values activeUnit = phase active := by
  obtain ⟨hc, hs⟩ := active_components
  have ha : amplitude ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v, u_pos]))
  rw [activeUnit, CExpr.value_div, CExpr.value_real]
  apply Complex.ext
  all_goals
    simp [CExpr.value, Expr.value, values, uExpr, vExpr, u, v, phase, hc, hs,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]
    field_simp [ha]

theorem nodeUnit_phase (j : Fin 3) : CExpr.value values (nodeUnit j) = phase (node j) := by
  fin_cases j
  · change CExpr.value values (activeUnit * halfUnit.conj) = phase (active - heptagonL / 2)
    rw [CExpr.value_mul, CExpr.value_conj, activeUnit_phase, halfUnit_phase,
      ← BlochResidualIdentification.phase_sub]
  · exact activeUnit_phase
  · change CExpr.value values (halfUnit.powExpr 3 * activeUnit.conj) =
      phase (3 * heptagonL / 2 - active)
    rw [CExpr.value_mul, CExpr.value_powExpr, CExpr.value_conj,
      activeUnit_phase, halfUnit_phase, ← ResidualTrig.phase_nat_mul,
      ← BlochResidualIdentification.phase_sub]
    congr 1
    push_cast
    ring

theorem node_real_value (j : Fin 3) : Expr.value values (nodeUnit j).re = Real.cos (node j) :=
  congrArg Complex.re (nodeUnit_phase j)
theorem node_imag_value (j : Fin 3) : Expr.value values (nodeUnit j).im = Real.sin (node j) :=
  congrArg Complex.im (nodeUnit_phase j)

theorem node_domain (j : Fin 3) : node j ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have ht₀ := active_pos
  have ht₁ := active_lt_pi_div_two
  fin_cases j <;> dsimp [node] <;> constructor <;>
    (try simp only [heptagonL]) <;> linarith [ht₀, ht₁, Real.pi_pos]

theorem angle_checks : ∀ j : Fin 3,
    Expr.safe boxes (nodeUnit j).im = true ∧
      nodeLower j - nodeLower j ^ 3 / 6 + nodeLower j ^ 5 / 100 <
        (Expr.bounds boxes (nodeUnit j).im).lower ∧
      (Expr.bounds boxes (nodeUnit j).im).upper < nodeUpper j - nodeUpper j ^ 3 / 6 := by decide +kernel

theorem node_bounds (j : Fin 3) : (nodeLower j : ℝ) < node j ∧ node j < (nodeUpper j : ℝ) := by
  have h := Expr.bounds_sound boxes values values_contained (nodeUnit j).im (angle_checks j).1
  rw [node_imag_value] at h
  have hlo : (0 : ℝ) ≤ nodeLower j := by fin_cases j <;> norm_num [nodeLower]
  have hhi : (0 : ℝ) ≤ nodeUpper j := by fin_cases j <;> norm_num [nodeUpper]
  have hsmall : |(nodeLower j : ℝ)| ≤ 1 := by fin_cases j <;> norm_num [nodeLower]
  have hsinlo := (abs_le.mp (Real.sin_bound hsmall)).2
  rw [abs_of_nonneg hlo] at hsinlo
  have hsinhi := Real.sin_ge_sub_cube hhi
  have hlo' : (nodeLower j : ℝ) - (nodeLower j : ℝ) ^ 3 / 6 + (nodeLower j : ℝ) ^ 5 / 100 <
      (Expr.bounds boxes (nodeUnit j).im).lower := by exact_mod_cast (angle_checks j).2.1
  have hhi' : ((Expr.bounds boxes (nodeUnit j).im).upper : ℝ) <
      (nodeUpper j : ℝ) - (nodeUpper j : ℝ) ^ 3 / 6 := by exact_mod_cast (angle_checks j).2.2
  have hlodom : (nodeLower j : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    fin_cases j <;> norm_num [nodeLower] <;> constructor <;> linarith [Real.pi_gt_d6]
  have hhidom : (nodeUpper j : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    fin_cases j <;> norm_num [nodeUpper] <;> constructor <;> linarith [Real.pi_gt_d6]
  exact ⟨(Real.strictMonoOn_sin.lt_iff_lt hlodom (node_domain j)).mp (by linarith [h.1]),
    (Real.strictMonoOn_sin.lt_iff_lt (node_domain j) hhidom).mp (by linarith [h.2])⟩

theorem node_order : 0 < node 0 ∧ node 0 < node 1 ∧ node 1 < node 2 ∧ node 2 < heptagonL := by
  have h₀ := node_bounds 0
  have h₁ := node_bounds 1
  have h₂ := node_bounds 2
  norm_num [nodeLower, nodeUpper] at h₀ h₁ h₂
  exact ⟨by linarith, by linarith, by linarith, by linarith [HeptagonRoot.angle_bounds.1]⟩

theorem node_complement : node 0 + node 2 = heptagonL := by simp [node]; ring

/-- This explicit phase attains the actual isosceles oscillation maximum. -/
theorem active_attains : HeptagonIsosceles.g active = heptagonIsoscelesOscillation := by
  have ht := node_bounds 1
  norm_num [nodeLower, nodeUpper, node] at ht
  have ha : 0 < amplitude := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v, u_pos])
  have hhar : HeptagonIsosceles.harmonic active = amplitude := by
    unfold HeptagonIsosceles.harmonic
    rw [active_components.1, active_components.2]
    field_simp [ne_of_gt ha]
    nlinarith [show amplitude ^ 2 = u ^ 2 + v ^ 2 from Real.sq_sqrt (by positivity)]
  rw [second_piece (by linarith [HeptagonRoot.angle_bounds.2])
    (by linarith [HeptagonRoot.angle_bounds.1]), hhar, ← peak_eq_named]
  rfl

def initialExpr : Expr :=
  (Expr.var 4 * (fullUnit * activeUnit.conj).im -
    (fullUnit * (nodeUnit 0).conj).im + (fullUnit * (nodeUnit 2).conj).im) /
      (Expr.var 4 * Expr.var 1)
def terminalExpr : Expr :=
  (Expr.var 4 * activeUnit.re - (nodeUnit 0).re + (nodeUnit 2).re) /
    (Expr.var 4 * Expr.var 1)
def hExpr : Expr := (1 + 1 / Expr.var 4 - peakExpr) / Expr.var 4
def areaExpr : Expr := (Expr.var 6 - 7 * Expr.var 0 / Expr.var 1) / 2
def factorExpr : Expr := areaExpr / (14 * hExpr)
def scalarExpr : Fin 4 → Expr := ![initialExpr, terminalExpr, factorExpr, 1 / Expr.var 4]
def scalarValue : Fin 4 → ℝ := ![initial, terminal, factor, 1 / s]
def scalarBox : Fin 4 → Interval :=
  ![⟨-28 / 1000, -27 / 1000⟩, ⟨1, 1003 / 1000⟩, ⟨0, 13 / 280⟩, ⟨7 / 10, 71 / 100⟩]

theorem complement_imag_value (j : Fin 3) :
    Expr.value values (fullUnit * (nodeUnit j).conj).im = Real.sin (heptagonL - node j) := by
  have h := CExpr.value_mul values fullUnit (nodeUnit j).conj
  rw [CExpr.value_conj, fullUnit_phase, nodeUnit_phase, ← BlochResidualIdentification.phase_sub] at h
  exact congrArg Complex.im h

theorem scalarExpr_value (j : Fin 4) : Expr.value values (scalarExpr j) = scalarValue j := by
  have hactive : Expr.value values activeUnit.re = Real.cos active :=
    congrArg Complex.re activeUnit_phase
  have hcomp : Expr.value values (fullUnit * activeUnit.conj).im = Real.sin (heptagonL - active) :=
    complement_imag_value 1
  have hpeak : Expr.value values peakExpr = heptagonIsoscelesOscillation := by
    rw [← peak_eq_named]
    simp [Expr.value, peakExpr, radiusExpr, values, peak, heptagonCircumradius]
    <;> ring
  fin_cases j
  · change Expr.value values initialExpr = initial
    simp only [initialExpr, Expr.value_add, Expr.value_sub, Expr.value_mul, Expr.value_div,
      complement_imag_value, hcomp, initial]
    simp [Expr.value, values]
  · change Expr.value values terminalExpr = terminal
    simp only [terminalExpr, Expr.value_add, Expr.value_sub, Expr.value_mul, Expr.value_div,
      hactive, node_real_value, terminal]
    simp [Expr.value, values]
  · change Expr.value values factorExpr = factor
    simp only [factorExpr, hExpr, areaExpr, Expr.value_add, Expr.value_sub, Expr.value_mul,
      Expr.value_div, hpeak,
      factor, H, heptagonArea, Real.tan_eq_sin_div_cos, isoscelesBeta, s]
    norm_num [Expr.value, values, s] <;> ring
  · simp [scalarExpr, scalarValue, Expr.value, values]

theorem scalar_checks : ∀ j : Fin 4,
    Expr.safe boxes (scalarExpr j) = true ∧
      (scalarBox j).lower < (Expr.bounds boxes (scalarExpr j)).lower ∧
      (Expr.bounds boxes (scalarExpr j)).upper < (scalarBox j).upper := by decide +kernel

theorem scalar_bounds (j : Fin 4) :
    ((scalarBox j).lower : ℝ) < scalarValue j ∧ scalarValue j < ((scalarBox j).upper : ℝ) := by
  have h := Expr.bounds_sound boxes values values_contained (scalarExpr j) (scalar_checks j).1
  rw [scalarExpr_value] at h
  exact ⟨lt_of_lt_of_le (by exact_mod_cast (scalar_checks j).2.1) h.1,
    lt_of_le_of_lt h.2 (by exact_mod_cast (scalar_checks j).2.2)⟩

theorem initial_bounds : -(28 / 1000 : ℝ) < initial ∧ initial < -(27 / 1000 : ℝ) := by
  convert scalar_bounds 0 using 1 <;> norm_num [scalarValue, scalarBox]
theorem terminal_bounds : (1 : ℝ) < terminal ∧ terminal < 1003 / 1000 := by
  simpa [scalarValue, scalarBox] using scalar_bounds 1
theorem factor_bounds : 0 < factor ∧ factor < 13 / 280 := by
  simpa [scalarValue, scalarBox] using scalar_bounds 2
theorem H_pos : 0 < H := by
  by_contra hn
  have hH : H ≤ 0 := le_of_not_gt hn
  have hden : 14 * H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hH
  have hfactor : factor ≤ 0 := div_nonpos_of_nonneg_of_nonpos heptagonArea_pos.le hden
  linarith [factor_bounds.1]
theorem inv_s_bounds : (7 / 10 : ℝ) < 1 / s ∧ 1 / s < 71 / 100 := by
  simpa [scalarValue, scalarBox] using scalar_bounds 3

def endpoint : Fin 4 → ℝ := ![0, node 0, node 1, node 2]
def endpointLower : Fin 4 → ℚ := ![0, nodeLower 0, nodeLower 1, nodeLower 2]
def endpointCosExpr : Fin 4 → Expr := ![1, (nodeUnit 0).re, (nodeUnit 1).re, (nodeUnit 2).re]
def endpointW : Fin 4 → ℝ :=
  ![initial, initial * Real.cos (node 0),
    initial * Real.cos active + (1 / s) * b, terminal * Real.sin (node 0)]
def endpointWExpr : Fin 4 → Expr :=
  ![initialExpr, initialExpr * (nodeUnit 0).re,
    initialExpr * activeUnit.re + Expr.var 2 / Expr.var 4, terminalExpr * (nodeUnit 0).im]
def endpointGapExpr (j : Fin 4) : Expr :=
  endpointCosExpr j / (2 * Expr.var 1) - 1 / 2 - factorExpr * endpointWExpr j -
    Expr.const (1 / 20) * (Expr.var 6 / 14 - Expr.const (endpointLower j))

theorem endpointGapExpr_value (j : Fin 4) : Expr.value values (endpointGapExpr j) =
    HeptagonCalibration.reference (endpoint j) - factor * endpointW j -
      (1 / 20 : ℝ) * (heptagonL - endpointLower j) := by
  have hi : Expr.value values initialExpr = initial := scalarExpr_value 0
  have ht : Expr.value values terminalExpr = terminal := scalarExpr_value 1
  have hf : Expr.value values factorExpr = factor := scalarExpr_value 2
  have hc : Expr.value values activeUnit.re = Real.cos active := congrArg Complex.re activeUnit_phase
  fin_cases j <;>
    simp [endpointGapExpr, endpointCosExpr, endpointWExpr, endpointLower, endpoint, endpointW,
      hi, ht, hf, hc, node_real_value, node_imag_value] <;>
    simp [Expr.value, HeptagonCalibration.reference, heptagonCircumradius, heptagonL, values, node] <;>
    ring

theorem endpoint_checks : ∀ j : Fin 4,
    Expr.safe boxes (endpointGapExpr j) = true ∧
      0 < (Expr.bounds boxes (endpointGapExpr j)).lower := by decide +kernel

theorem endpoint_calibration (j : Fin 4) :
    (1 / 20 : ℝ) * (heptagonL - endpoint j) <
      HeptagonCalibration.reference (endpoint j) - factor * endpointW j := by
  have h := Expr.bounds_sound boxes values values_contained (endpointGapExpr j) (endpoint_checks j).1
  have hp : 0 < Expr.value values (endpointGapExpr j) :=
    lt_of_lt_of_le (by exact_mod_cast (endpoint_checks j).2) h.1
  rw [endpointGapExpr_value] at hp
  have hlo : (endpointLower j : ℝ) ≤ endpoint j := by
    fin_cases j
    · simp [endpointLower, endpoint]
    · exact (node_bounds 0).1.le
    · exact (node_bounds 1).1.le
    · exact (node_bounds 2).1.le
  linarith

end Linderholm.HeptagonIsoCalibration
