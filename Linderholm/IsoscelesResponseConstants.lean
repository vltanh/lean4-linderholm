/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.IsoscelesProximityConstants
public import Linderholm.LocalResponseKernels

/-!
# Genuine third and fifth isosceles response multipliers

Exact shifts and reflection express the active isosceles projection in
terms of Bloch cells. Rational interval evaluation gives lower bounds for
the norms of the third and fifth response multipliers.
-/

@[expose] public section
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Set

namespace Linderholm.IsoscelesLocalResponse

open IntervalCertificate ResidualCoefficients HeptagonIsoCalibration
open BlochGreen Certificate
open ResidualTrig (phase)

def switchLower : Fin 2 → ℚ := ![1 / 3, 1 / 9]
def mode (j : Fin 2) : ℕ := residualHarmonic (LocalResponse.residualIndex j)
def center (j : Fin 2) : ℂ :=
  (Real.sqrt 2 : ℂ) * projectedTriangle (mode j)
    (residual_gap_pos (LocalResponse.residualIndex j)).ne'
      (active - Real.pi / 4) (Real.pi / 4) heptagonL

theorem mode_bounds (j : Fin 2) : 3 ≤ mode j ∧ mode j ≤ 11 := by
  fin_cases j <;> norm_num [mode, residualHarmonic, LocalResponse.residualIndex]

theorem center_cell (j : Fin 2) : center j =
    -(Real.sqrt 2 : ℂ) * star (cell (mode j) (heptagonL - active)) +
      phase (-2 * (mode j : ℝ) * heptagonP) * cell (mode j) (node 0) +
      phase (2 * (mode j : ℝ) * heptagonP) * star (cell (mode j) (node 2)) := by
  let n := mode j
  let hg : gap n ≠ 0 := (residual_gap_pos (LocalResponse.residualIndex j)).ne'
  have hp : heptagonL < heptagonP := by unfold heptagonL heptagonP; linarith [Real.pi_pos]
  have hn := mode_bounds j
  have ha : active ∈ Ioo 0 heptagonL := by
    have h := node_order
    change 0 < node 0 ∧ node 0 < active ∧ active < node 2 ∧ node 2 < heptagonL at h
    exact ⟨h.1.trans h.2.1, h.2.2.1.trans h.2.2.2⟩
  have h₀ : heptagonL - active ∈ Icc 0 heptagonP := by
    constructor <;> linarith [ha.1, ha.2]
  have h₁ : node 0 ∈ Icc 0 heptagonP := by
    constructor
    · exact node_order.1.le
    · linarith [node_order.2.1, node_order.2.2.1, node_order.2.2.2]
  have h₂ : node 2 ∈ Icc 0 heptagonP := by
    constructor
    · linarith [node_order.1, node_order.2.1, node_order.2.2.1]
    · exact node_order.2.2.2.le.trans hp.le
  have hleg₁ := green_add_int_period n hg (node 0) (-2)
  have hleg₂ := green_add_int_period n hg (-node 2) 2
  rw [green_eq_cell n hg h₁] at hleg₁
  rw [green_neg hn.1 hn.2 hg, green_eq_cell n hg h₂] at hleg₂
  have ha₀ : active - Real.pi / 4 + Real.pi / 4 - heptagonL =
      -(heptagonL - active) := by ring
  have ha₁ : active - Real.pi / 4 - heptagonL = node 0 + (-2 : ℤ) * heptagonP := by
    norm_num only [Int.cast_neg, Int.cast_ofNat]
    simp [node, heptagonL, heptagonP]
    ring
  have ha₂ : active - Real.pi / 4 + Real.pi / 2 - heptagonL =
      -node 2 + (2 : ℤ) * heptagonP := by
    norm_num only [Int.cast_ofNat]
    simp [node, heptagonL, heptagonP]
    ring
  have he₁ : (n : ℝ) * (-2 : ℤ) * heptagonP = -2 * (n : ℝ) * heptagonP := by
    norm_num only [Int.cast_neg, Int.cast_ofNat]
    ring
  have he₂ : (n : ℝ) * (2 : ℤ) * heptagonP = 2 * (n : ℝ) * heptagonP := by
    norm_num only [Int.cast_ofNat]
    ring
  rw [he₁] at hleg₁
  rw [he₂] at hleg₂
  unfold center projectedTriangle
  change (Real.sqrt 2 : ℂ) *
      (-green n hg (active - Real.pi / 4 + Real.pi / 4 - heptagonL) +
        (Real.cos (Real.pi / 4) : ℂ) * green n hg (active - Real.pi / 4 - heptagonL) +
        (Real.sin (Real.pi / 4) : ℂ) *
          green n hg (active - Real.pi / 4 + Real.pi / 2 - heptagonL)) = _
  rw [ha₀, ha₁, ha₂, green_neg hn.1 hn.2 hg, green_eq_cell n hg h₀,
    hleg₁, hleg₂, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  calc
    _ = -(Real.sqrt 2 : ℂ) * star (cell n (heptagonL - active)) +
        ((Real.sqrt 2 : ℂ) ^ 2 / 2) *
          (phase (-2 * (n : ℝ) * heptagonP) * cell n (node 0)) +
        ((Real.sqrt 2 : ℂ) ^ 2 / 2) *
          (phase (2 * (n : ℝ) * heptagonP) * star (cell n (node 2))) := by ring
    _ = _ := by rw [hs]; norm_num <;> rfl

def qExpr : CExpr := HeptagonIsoCalibration.fullUnit
def pExpr : Expr := .var 6 / 7
def gapExpr (n : ℕ) : Expr := (qExpr.powExpr 2).re - (qExpr.powExpr (2 * n)).re
def aExpr (n : ℕ) : Expr := pExpr * (qExpr.powExpr 2).im / (2 * gapExpr n)
def bExpr (n : ℕ) : CExpr :=
  ⟨-pExpr / 2, pExpr * (qExpr.powExpr (2 * n)).im / (2 * gapExpr n)⟩
def cellExpr (n : ℕ) (w : CExpr) : CExpr :=
  CExpr.real (aExpr n) * CExpr.real w.re + bExpr n * CExpr.real w.im
def complementUnit : CExpr := qExpr * HeptagonIsoCalibration.activeUnit.conj
def centerExpr (j : Fin 2) : CExpr :=
  -(CExpr.real (.var 4)) * (cellExpr (mode j) complementUnit).conj +
    (qExpr.powExpr (4 * mode j)).conj * cellExpr (mode j) (HeptagonIsoCalibration.nodeUnit 0) +
    qExpr.powExpr (4 * mode j) * (cellExpr (mode j) (HeptagonIsoCalibration.nodeUnit 2)).conj
def normExpr (j : Fin 2) : Expr :=
  (centerExpr j).re * (centerExpr j).re + (centerExpr j).im * (centerExpr j).im

theorem values_eq : IsoscelesProximity.geometricValues = HeptagonIsoCalibration.values := rfl

theorem q_value : CExpr.value IsoscelesProximity.geometricValues qExpr = phase heptagonL := rfl

theorem q_power_value (n : ℕ) :
    CExpr.value IsoscelesProximity.geometricValues (qExpr.powExpr n) =
      phase ((n : ℝ) * heptagonL) := by
  rw [CExpr.value_powExpr, q_value, ResidualTrig.phase_nat_mul]

theorem p_value : Expr.value IsoscelesProximity.geometricValues pExpr = heptagonP := by
  rw [pExpr, Expr.value_div]
  norm_num [Expr.value, IsoscelesProximity.geometricValues, heptagonP]

theorem gap_value (n : ℕ) :
    Expr.value IsoscelesProximity.geometricValues (gapExpr n) = gap n := by
  have hc := congrArg Complex.re (q_power_value 2)
  have hn := congrArg Complex.re (q_power_value (2 * n))
  change Expr.value IsoscelesProximity.geometricValues (qExpr.powExpr 2).re =
    Real.cos (2 * heptagonL) at hc
  change Expr.value IsoscelesProximity.geometricValues (qExpr.powExpr (2 * n)).re =
    Real.cos (((2 * n : ℕ) : ℝ) * heptagonL) at hn
  simp only [gapExpr, Expr.value_sub, hc, hn, gap]
  unfold heptagonP heptagonL
  push_cast
  congr 1 <;> congr 1 <;> ring

theorem power_imag_value (n : ℕ) :
    Expr.value IsoscelesProximity.geometricValues (qExpr.powExpr (2 * n)).im =
      Real.sin ((n : ℝ) * heptagonP) := by
  have h := congrArg Complex.im (q_power_value (2 * n))
  change Expr.value IsoscelesProximity.geometricValues (qExpr.powExpr (2 * n)).im =
    Real.sin (((2 * n : ℕ) : ℝ) * heptagonL) at h
  convert h using 1
  congr 1
  unfold heptagonP heptagonL
  push_cast
  ring

theorem a_value (n : ℕ) :
    Expr.value IsoscelesProximity.geometricValues (aExpr n) = greenA n := by
  have h := power_imag_value 1
  norm_num only [Nat.mul_one, Nat.cast_one, one_mul] at h
  simp only [aExpr, Expr.value_mul, Expr.value_div, p_value, gap_value, h, greenA]
  norm_num [Expr.value]

theorem b_value (n : ℕ) : CExpr.value IsoscelesProximity.geometricValues (bExpr n) = greenB n := by
  apply Complex.ext
  · have hneg : Expr.value IsoscelesProximity.geometricValues (-pExpr) =
        -Expr.value IsoscelesProximity.geometricValues pExpr := rfl
    simp only [bExpr, CExpr.value, Expr.value_div, hneg, p_value, greenB]
    norm_num [Expr.value]
  · simp only [bExpr, CExpr.value, Expr.value_mul, Expr.value_div, p_value, gap_value,
      power_imag_value, greenB]
    norm_num [Expr.value]

theorem cell_value (n : ℕ) (w : CExpr) (x : ℝ)
    (hw : CExpr.value IsoscelesProximity.geometricValues w = phase x) :
    CExpr.value IsoscelesProximity.geometricValues (cellExpr n w) = cell n x := by
  have hc : Expr.value IsoscelesProximity.geometricValues w.re = Real.cos x := congrArg Complex.re hw
  have hs : Expr.value IsoscelesProximity.geometricValues w.im = Real.sin x := congrArg Complex.im hw
  rw [cellExpr, CExpr.value_add, CExpr.value_mul, CExpr.value_mul,
    CExpr.value_real, CExpr.value_real, CExpr.value_real, a_value, b_value, hc, hs]
  rfl

theorem complement_value :
    CExpr.value IsoscelesProximity.geometricValues complementUnit = phase (heptagonL - active) := by
  rw [complementUnit, CExpr.value_mul, CExpr.value_conj, q_value, values_eq,
    HeptagonIsoCalibration.activeUnit_phase, ← BlochResidualIdentification.phase_sub]

theorem centerExpr_value (j : Fin 2) :
    CExpr.value IsoscelesProximity.geometricValues (centerExpr j) = center j := by
  have hnode (i : Fin 3) : CExpr.value IsoscelesProximity.geometricValues
      (HeptagonIsoCalibration.nodeUnit i) = phase (node i) := by
    rw [values_eq]
    exact HeptagonIsoCalibration.nodeUnit_phase i
  have hp : phase (((4 * mode j : ℕ) : ℝ) * heptagonL) =
      phase (2 * (mode j : ℝ) * heptagonP) := by
    congr 1
    unfold heptagonL heptagonP
    push_cast
    ring
  rw [centerExpr, CExpr.value_add, CExpr.value_add, CExpr.value_mul, CExpr.value_mul,
    CExpr.value_mul, CExpr.value_neg, CExpr.value_real, CExpr.value_conj,
    CExpr.value_conj, CExpr.value_conj, cell_value _ _ _ complement_value,
    cell_value _ _ _ (hnode 0), cell_value _ _ _ (hnode 2), q_power_value, hp]
  rw [← BlochGreen.phase_neg]
  have he : -(2 * (mode j : ℝ) * heptagonP) = -2 * (mode j : ℝ) * heptagonP := by ring
  rw [he]
  change -(Real.sqrt 2 : ℂ) * star (cell (mode j) (heptagonL - active)) +
    phase (-2 * (mode j : ℝ) * heptagonP) * cell (mode j) (node 0) +
    phase (2 * (mode j : ℝ) * heptagonP) * star (cell (mode j) (node 2)) = _
  exact (center_cell j).symm

theorem normExpr_value (j : Fin 2) :
    Expr.value IsoscelesProximity.geometricValues (normExpr j) = ‖center j‖ ^ 2 := by
  have hr := congrArg Complex.re (centerExpr_value j)
  have hi := congrArg Complex.im (centerExpr_value j)
  change Expr.value IsoscelesProximity.geometricValues (centerExpr j).re = (center j).re at hr
  change Expr.value IsoscelesProximity.geometricValues (centerExpr j).im = (center j).im at hi
  simp only [normExpr, Expr.value_add, Expr.value_mul, hr, hi, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply]

theorem response_checks : ∀ j : Fin 2,
    Expr.safe IsoscelesProximity.geometricBoxes (normExpr j) = true ∧
      switchLower j ^ 2 ≤ (Expr.bounds IsoscelesProximity.geometricBoxes (normExpr j)).lower := by
  decide +kernel

theorem switch_lower (j : Fin 2) : (switchLower j : ℝ) ≤
    Real.sqrt 2 * ‖projectedTriangle (residualHarmonic (LocalResponse.residualIndex j))
      (residual_gap_pos (LocalResponse.residualIndex j)).ne'
        (active - Real.pi / 4) (Real.pi / 4) heptagonL‖ := by
  have h := Expr.bounds_sound IsoscelesProximity.geometricBoxes
    IsoscelesProximity.geometricValues IsoscelesProximity.geometric_contained
      (normExpr j) (response_checks j).1
  rw [normExpr_value] at h
  have hb : (switchLower j : ℝ) ^ 2 ≤
      (Expr.bounds IsoscelesProximity.geometricBoxes (normExpr j)).lower := by
    exact_mod_cast (response_checks j).2
  have hc : 0 ≤ (switchLower j : ℝ) := by fin_cases j <;> norm_num [switchLower]
  have hn := norm_nonneg (center j)
  have hnorm : (switchLower j : ℝ) ≤ ‖center j‖ := by nlinarith [h.1]
  simpa only [center, mode, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num))] using hnorm

end Linderholm.IsoscelesLocalResponse
