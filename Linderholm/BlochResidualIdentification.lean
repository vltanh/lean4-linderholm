module

public import Linderholm.BlochGreen
public import Linderholm.HeptagonB1

@[expose] public section

/-!
# Identifying the actual reflected Bloch interpolant

This file connects the algebraic coefficient expressions with the actual
root angles and the continuous Fourier Green kernel.  The three switches
are the true angles, and their order comes from the proved tangent boxes.
Source draft only; no Lean process has been run.
-/

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Linderholm.BlochResidualIdentification

open Set BlochGreen ResidualCoefficients IntervalCertificate Certificate
open ResidualTrig (phase)

def knotAngle (z : ℝ) : Fin 3 → ℝ :=
  ![HeptagonRight.orientation z + heptagonAlpha z - 5 * heptagonL,
    heptagonP - HeptagonRight.orientation z,
    HeptagonRight.orientation z - heptagonL]

theorem twiceL : 2 * heptagonL = heptagonP := by
  unfold heptagonL heptagonP
  ring

theorem alphaUnit_phase (z : ℝ) :
    CExpr.value (inputValues z) alphaUnitExpr = phase (heptagonAlpha z) := by
  have hu : HeptagonRoot.U z ≠ 0 := (HeptagonRoot.u_pos z).ne'
  rw [alphaUnit_value]
  apply Complex.ext
  all_goals
    simp [phase, heptagonAlpha, Real.cos_arctan, Real.sin_arctan,
      Complex.div_re, Complex.div_im, Complex.normSq_apply, HeptagonRoot.U] at *
    field_simp [hu]

theorem tUnit_phase {z : ℝ} (hz : RootSpecification z) :
    CExpr.value (inputValues z) tUnitExpr = phase (HeptagonRight.orientation z) := by
  have hv : HeptagonRoot.V z ≠ 0 := (HeptagonRoot.v_pos z).ne'
  obtain ⟨hc, hs⟩ := HeptagonRight.orientation_components hz.1.le hz.2.1.le
  rw [tUnit_value]
  apply Complex.ext
  all_goals
    simp [phase, hc, hs, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    field_simp [hv]

theorem phase_sub (x y : ℝ) : phase (x - y) = phase x * star (phase y) := by
  rw [sub_eq_add_neg, ResidualTrig.phase_add, BlochGreen.phase_neg]

theorem angleUnit_phase {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    CExpr.value (inputValues z) (angleUnitExpr j) = phase (knotAngle z j) := by
  fin_cases j
  · change CExpr.value (inputValues z)
      (tUnitExpr * alphaUnitExpr * (qExpr.powExpr 5).conj) =
      phase (HeptagonRight.orientation z + heptagonAlpha z - 5 * heptagonL)
    rw [CExpr.value_mul, CExpr.value_mul, CExpr.value_conj,
      tUnit_phase hz, alphaUnit_phase, qPower_value, phase_sub, ResidualTrig.phase_add]
  · change CExpr.value (inputValues z) (qExpr.powExpr 2 * tUnitExpr.conj) =
      phase (heptagonP - HeptagonRight.orientation z)
    rw [CExpr.value_mul, CExpr.value_conj, qPower_value, tUnit_phase hz,
      twiceL, phase_sub]
  · change CExpr.value (inputValues z) (tUnitExpr * qExpr.conj) =
      phase (HeptagonRight.orientation z - heptagonL)
    rw [CExpr.value_mul, CExpr.value_conj, tUnit_phase hz, qExpr_value, phase_sub]

theorem knotAngle_mem_cell {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    knotAngle z j ∈ Ioo 0 heptagonP := by
  obtain ⟨ht₀, ht₁, ha₀, ha₁⟩ := HeptagonRight.feasible_b1 hz.1.le hz.2.1.le
  have hP := twiceL
  rw [← twiceL]
  fin_cases j <;> dsimp [knotAngle] <;> constructor <;> linarith

theorem tangentKnot_eq {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    tangentKnot z j = Real.tan (knotAngle z j) := by
  have hr := congrArg Complex.re (angleUnit_phase hz j)
  have hi := congrArg Complex.im (angleUnit_phase hz j)
  change Expr.value (inputValues z) (angleUnitExpr j).re =
    Real.cos (knotAngle z j) at hr
  change Expr.value (inputValues z) (angleUnitExpr j).im =
    Real.sin (knotAngle z j) at hi
  simp only [tangentKnot, tangentKnotExpr, Expr.value, hr, hi, Real.tan_eq_sin_div_cos]

theorem knotAngle_mem_tan_domain {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    knotAngle z j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have h := knotAngle_mem_cell hz j
  have hp : heptagonP < Real.pi / 2 := by unfold heptagonP; linarith [Real.pi_pos]
  exact ⟨by linarith [h.1, Real.pi_pos], h.2.trans hp⟩

/-- In particular the first angle is below L; the coarser B1 strip alone
only put it below 2L. -/
theorem knotAngle_mem_half_cell {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    knotAngle z j ∈ Ioo 0 heptagonL := by
  have hk := knotAngle_mem_cell hz j
  refine ⟨hk.1, ?_⟩
  have htan := tangentKnot_enclosed hz j
  rw [tangentKnot_eq hz] at htan
  have hbound : (residualIntervalUpper j.castSucc : ℝ) < heptagonL := by
    have hL := HeptagonRoot.angle_bounds.1
    fin_cases j <;> norm_num [residualIntervalUpper] <;> linarith
  have htanL := Real.lt_tan heptagonL_pos heptagonL_lt_pi_div_two
  have hLdomain : heptagonL ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [heptagonL_pos, Real.pi_pos], heptagonL_lt_pi_div_two⟩
  exact (Real.strictMonoOn_tan.lt_iff_lt (knotAngle_mem_tan_domain hz j) hLdomain).mp
    (htan.2.trans_lt (hbound.trans htanL))

theorem knotAngle_order {z : ℝ} (hz : RootSpecification z) :
    knotAngle z 0 < knotAngle z 1 ∧ knotAngle z 1 < knotAngle z 2 := by
  have h₀ := tangentKnot_enclosed hz 0
  have h₁ := tangentKnot_enclosed hz 1
  have h₂ := tangentKnot_enclosed hz 2
  have ht₀ : Real.tan (knotAngle z 0) < Real.tan (knotAngle z 1) := by
    rw [← tangentKnot_eq hz, ← tangentKnot_eq hz]
    norm_num [residualIntervalLower, residualIntervalUpper] at h₀ h₁
    linarith
  have ht₁ : Real.tan (knotAngle z 1) < Real.tan (knotAngle z 2) := by
    rw [← tangentKnot_eq hz, ← tangentKnot_eq hz]
    norm_num [residualIntervalLower, residualIntervalUpper] at h₁ h₂
    linarith
  exact ⟨(Real.strictMonoOn_tan.lt_iff_lt (knotAngle_mem_tan_domain hz 0)
    (knotAngle_mem_tan_domain hz 1)).mp ht₀,
    (Real.strictMonoOn_tan.lt_iff_lt (knotAngle_mem_tan_domain hz 1)
      (knotAngle_mem_tan_domain hz 2)).mp ht₁⟩

theorem qRe_value (z : ℝ) (m : ℕ) :
    Expr.value (inputValues z) (qExpr.powExpr m).re = Real.cos ((m : ℝ) * heptagonL) :=
  congrArg Complex.re (qPower_value z m)

theorem qIm_value (z : ℝ) (m : ℕ) :
    Expr.value (inputValues z) (qExpr.powExpr m).im = Real.sin ((m : ℝ) * heptagonL) :=
  congrArg Complex.im (qPower_value z m)

theorem greenAExpr_value (z : ℝ) (n : ℕ) :
    Expr.value (inputValues z) (greenAExpr n) = greenA n := by
  simp only [greenAExpr, Expr.value, qRe_value, qIm_value]
  have he : ((2 * n : ℕ) : ℝ) * heptagonL = (n : ℝ) * heptagonP := by
    push_cast
    rw [← twiceL]
    ring
  rw [twiceL, he]
  rfl

theorem greenBExpr_value (z : ℝ) (n : ℕ) :
    CExpr.value (inputValues z) (greenBExpr n) = greenB n := by
  have he : ((2 * n : ℕ) : ℝ) * heptagonL = (n : ℝ) * heptagonP := by
    push_cast
    rw [← twiceL]
    ring
  apply Complex.ext <;>
    simp only [greenBExpr, CExpr.value, Expr.value, qRe_value, qIm_value,
      twiceL, he] <;> rfl

theorem greenExpr_value (z : ℝ) (n : ℕ) (v : CExpr) (x : ℝ)
    (hv : CExpr.value (inputValues z) v = phase x) :
    CExpr.value (inputValues z) (greenExpr n v) = cell n x := by
  have hr : Expr.value (inputValues z) v.re = Real.cos x := congrArg Complex.re hv
  have hi : Expr.value (inputValues z) v.im = Real.sin x := congrArg Complex.im hv
  rw [greenExpr, CExpr.value_add, CExpr.value_mul, CExpr.value_real,
    CExpr.value_real, greenBExpr_value]
  simp only [Expr.value, greenAExpr_value, hr, hi, Complex.ofReal_mul]
  rfl

theorem greenDerivativeExpr_value (z : ℝ) (n : ℕ) (v : CExpr) (x : ℝ)
    (hv : CExpr.value (inputValues z) v = phase x) :
    CExpr.value (inputValues z) (greenDerivativeExpr n v) = cellDerivative n x := by
  have hr : Expr.value (inputValues z) v.re = Real.cos x := congrArg Complex.re hv
  have hi : Expr.value (inputValues z) v.im = Real.sin x := congrArg Complex.im hv
  rw [greenDerivativeExpr, CExpr.value_add, CExpr.value_mul, CExpr.value_real,
    CExpr.value_real, greenBExpr_value]
  simp only [Expr.value, greenAExpr_value, hr, hi, Complex.ofReal_mul, Complex.ofReal_neg]
  rfl

def centralValue (z : ℝ) (n : ℕ) : ℂ :=
  -phase ((n : ℝ) * 2 * heptagonP) * cell n (knotAngle z 0) +
    (Real.cos (heptagonAlpha z) : ℂ) * cell n (knotAngle z 2) +
    (Real.sin (heptagonAlpha z) : ℂ) * phase ((n : ℝ) * 3 * heptagonP) *
      cell n (HeptagonRight.orientation z)

def centralSlope (z : ℝ) (n : ℕ) : ℂ :=
  phase ((n : ℝ) * 2 * heptagonP) * cellDerivative n (knotAngle z 0) -
    (Real.cos (heptagonAlpha z) : ℂ) * cellDerivative n (knotAngle z 2) -
    (Real.sin (heptagonAlpha z) : ℂ) * phase ((n : ℝ) * 3 * heptagonP) *
      cellDerivative n (HeptagonRight.orientation z)

theorem s0Expr_value {z : ℝ} (hz : RootSpecification z) (n : ℕ) :
    CExpr.value (inputValues z) (s0Expr n) = centralValue z n := by
  have hc : Expr.value (inputValues z) alphaUnitExpr.re = Real.cos (heptagonAlpha z) :=
    congrArg Complex.re (alphaUnit_phase z)
  have hs : Expr.value (inputValues z) alphaUnitExpr.im = Real.sin (heptagonAlpha z) :=
    congrArg Complex.im (alphaUnit_phase z)
  have h4 : ((4 * n : ℕ) : ℝ) * heptagonL = (n : ℝ) * 2 * heptagonP := by
    push_cast
    rw [← twiceL]
    ring
  have h6 : ((6 * n : ℕ) : ℝ) * heptagonL = (n : ℝ) * 3 * heptagonP := by
    push_cast
    rw [← twiceL]
    ring
  simp only [s0Expr, CExpr.value_add, CExpr.value_mul, CExpr.value_neg,
    CExpr.value_real, qPower_value, h4, h6, hc, hs]
  rw [greenExpr_value _ _ _ _ (angleUnit_phase hz 0),
    greenExpr_value _ _ _ _ (angleUnit_phase hz 2),
    greenExpr_value _ _ _ _ (tUnit_phase hz)]
  rfl

theorem s1Expr_value {z : ℝ} (hz : RootSpecification z) (n : ℕ) :
    CExpr.value (inputValues z) (s1Expr n) = centralSlope z n := by
  have hc : Expr.value (inputValues z) alphaUnitExpr.re = Real.cos (heptagonAlpha z) :=
    congrArg Complex.re (alphaUnit_phase z)
  have hs : Expr.value (inputValues z) alphaUnitExpr.im = Real.sin (heptagonAlpha z) :=
    congrArg Complex.im (alphaUnit_phase z)
  have h4 : ((4 * n : ℕ) : ℝ) * heptagonL = (n : ℝ) * 2 * heptagonP := by
    push_cast
    rw [← twiceL]
    ring
  have h6 : ((6 * n : ℕ) : ℝ) * heptagonL = (n : ℝ) * 3 * heptagonP := by
    push_cast
    rw [← twiceL]
    ring
  simp only [s1Expr, CExpr.value_sub, CExpr.value_mul,
    CExpr.value_real, qPower_value, h4, h6, hc, hs]
  rw [greenDerivativeExpr_value _ _ _ _ (angleUnit_phase hz 0),
    greenDerivativeExpr_value _ _ _ _ (angleUnit_phase hz 2),
    greenDerivativeExpr_value _ _ _ _ (tUnit_phase hz)]
  rfl

def actualProjected (z : ℝ) (h : Fin 4) (θ : ℝ) : ℂ :=
  projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne'
    (HeptagonRight.orientation z) (heptagonAlpha z) θ

/-- The denominator in the rational component evaluator is the value of
the actual Fourier-projected triangle kernel at the reference switch. -/
theorem actualProjected_center {z : ℝ} (hz : RootSpecification z) (h : Fin 4) :
    actualProjected z h heptagonL = CExpr.value (inputValues z) (s0Expr (residualHarmonic h)) := by
  rw [s0Expr_value hz]
  have ht := HeptagonRight.orientation_in_strip hz.1.le hz.2.1.le
  have htcell : HeptagonRight.orientation z ∈ Icc 0 heptagonP := by
    rw [← twiceL]
    exact ⟨(heptagonL_pos.trans ht.1).le, ht.2.le⟩
  have h₁ : HeptagonRight.orientation z + heptagonAlpha z - heptagonL =
      knotAngle z 0 + (2 : ℤ) * heptagonP := by
    norm_num [knotAngle]
    rw [← twiceL]
    ring
  have h₃ : HeptagonRight.orientation z + Real.pi / 2 - heptagonL =
      HeptagonRight.orientation z + (3 : ℤ) * heptagonP := by
    norm_num
    unfold heptagonL heptagonP
    ring
  unfold actualProjected projectedTriangle
  rw [h₁, h₃, green_add_int_period, green_add_int_period,
    green_eq_cell _ _ ⟨(knotAngle_mem_cell hz 0).1.le, (knotAngle_mem_cell hz 0).2.le⟩,
    green_eq_cell _ _ htcell,
    show HeptagonRight.orientation z - heptagonL = knotAngle z 2 by rfl,
    green_eq_cell _ _ ⟨(knotAngle_mem_cell hz 2).1.le, (knotAngle_mem_cell hz 2).2.le⟩]
  norm_num only [Int.cast_ofNat]
  unfold centralValue
  ring

def denominatorNormExpr (n : ℕ) : Expr :=
  (s0Expr n).re * (s0Expr n).re + (s0Expr n).im * (s0Expr n).im

def spreadConstant : Fin 4 → ℚ := ![13, 31, 300, 230]

def spreadMarginExpr (h : Fin 4) : Expr :=
  Expr.const (spreadConstant h ^ 2) * denominatorNormExpr (residualHarmonic h) -
    Expr.const (16 * ((1 / 2 : ℚ) ^ 2 + mixImag h ^ 2))

theorem denominator_and_spread_checks :
    ∀ h : Fin 4,
      Expr.safe inputBoxes (denominatorNormExpr (residualHarmonic h)) = true ∧
      0 < (Expr.bounds inputBoxes (denominatorNormExpr (residualHarmonic h))).lower ∧
      Expr.safe inputBoxes (spreadMarginExpr h) = true ∧
      0 ≤ (Expr.bounds inputBoxes (spreadMarginExpr h)).lower := by
  decide

theorem denominatorNormExpr_value (z : ℝ) (n : ℕ) :
    Expr.value (inputValues z) (denominatorNormExpr n) =
      ‖CExpr.value (inputValues z) (s0Expr n)‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [denominatorNormExpr, CExpr.value, Expr.value, Complex.normSq_apply, pow_two]

theorem actualProjected_center_ne_zero {z : ℝ} (hz : RootSpecification z) (h : Fin 4) :
    actualProjected z h heptagonL ≠ 0 := by
  have hb := Expr.bounds_sound inputBoxes (inputValues z) (input_values_contained hz)
    (denominatorNormExpr (residualHarmonic h)) (denominator_and_spread_checks h).1
  have hl : (0 : ℝ) < (Expr.bounds inputBoxes
      (denominatorNormExpr (residualHarmonic h))).lower := by
    exact_mod_cast (denominator_and_spread_checks h).2.1
  rw [denominatorNormExpr_value, ← actualProjected_center hz h] at hb
  intro he
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hb
  linarith

theorem actual_spread_multiplier_le {z : ℝ} (hz : RootSpecification z) (h : Fin 4) :
    4 * ‖ResidualRecovery.symmetricMix (mixImag h : ℝ)‖ /
      ‖actualProjected z h heptagonL‖ ≤ (spreadConstant h : ℝ) := by
  have hn : 0 < ‖actualProjected z h heptagonL‖ :=
    norm_pos_iff.mpr (actualProjected_center_ne_zero hz h)
  have hb := Expr.bounds_sound inputBoxes (inputValues z) (input_values_contained hz)
    (spreadMarginExpr h) (denominator_and_spread_checks h).2.2.1
  have hl : (0 : ℝ) ≤ (Expr.bounds inputBoxes (spreadMarginExpr h)).lower := by
    exact_mod_cast (denominator_and_spread_checks h).2.2.2
  have hmargin : 0 ≤ (spreadConstant h : ℝ) ^ 2 *
      ‖actualProjected z h heptagonL‖ ^ 2 -
      16 * ‖ResidualRecovery.symmetricMix (mixImag h : ℝ)‖ ^ 2 := by
    have hv := denominatorNormExpr_value z (residualHarmonic h)
    rw [← actualProjected_center hz h] at hv
    have hmix : ‖ResidualRecovery.symmetricMix (mixImag h : ℝ)‖ ^ 2 =
        (1 / 2 : ℝ) ^ 2 + (mixImag h : ℝ) ^ 2 := by
      rw [Complex.sq_norm]
      simp [ResidualRecovery.symmetricMix, Complex.normSq_apply, pow_two]
    have h := hl.trans hb.1
    simp only [spreadMarginExpr, Expr.value, hv] at h
    push_cast at h
    rw [hmix]
    exact h
  have hc : (0 : ℝ) ≤ spreadConstant h := by fin_cases h <;> norm_num [spreadConstant]
  apply (div_le_iff₀ hn).2
  apply Analytic.le_of_sq_le_sq_right (mul_nonneg hc hn.le)
  nlinarith [hmargin]

/-! ## The exact three sine corrections -/

def centralFunction (z : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  -phase ((n : ℝ) * 2 * heptagonP) * cell n (knotAngle z 0 - u) +
    (Real.cos (heptagonAlpha z) : ℂ) * cell n (knotAngle z 2 - u) +
    (Real.sin (heptagonAlpha z) : ℂ) * phase ((n : ℝ) * 3 * heptagonP) *
      cell n (HeptagonRight.orientation z - u)

theorem centralFunction_eq (z : ℝ) (n : ℕ) (u : ℝ) :
    centralFunction z n u = centralValue z n * (Real.cos u : ℂ) +
      centralSlope z n * (Real.sin u : ℂ) := by
  simp only [centralFunction, cell_sub, centralValue, centralSlope]
  ring

theorem actualProjected_positive {z : ℝ} (hz : RootSpecification z) (h : Fin 4)
    (u : ℝ) (hu : u ∈ Icc 0 heptagonL) :
    actualProjected z h (heptagonL + u) =
      centralFunction z (residualHarmonic h) u +
      (if knotAngle z 0 < u then
        (heptagonP : ℂ) * phase ((residualHarmonic h : ℝ) * 2 * heptagonP) *
          (Real.sin (u - knotAngle z 0) : ℂ) else 0) +
      (if knotAngle z 2 < u then
        -(Real.cos (heptagonAlpha z) : ℂ) * (heptagonP : ℂ) *
          (Real.sin (u - knotAngle z 2) : ℂ) else 0) := by
  have hP := twiceL
  have hk₀ := knotAngle_mem_half_cell hz 0
  have hk₂ := knotAngle_mem_half_cell hz 2
  have ht := HeptagonRight.orientation_in_strip hz.1.le hz.2.1.le
  have h₁ : HeptagonRight.orientation z + heptagonAlpha z - (heptagonL + u) =
      (knotAngle z 0 - u) + (2 : ℤ) * heptagonP := by
    norm_num [knotAngle]
    rw [← twiceL]
    ring
  have h₂ : HeptagonRight.orientation z - (heptagonL + u) = knotAngle z 2 - u := by
    dsimp [knotAngle]
    ring
  have h₃ : HeptagonRight.orientation z + Real.pi / 2 - (heptagonL + u) =
      (HeptagonRight.orientation z - u) + (3 : ℤ) * heptagonP := by
    norm_num
    unfold heptagonL heptagonP
    ring
  have hx₁ : knotAngle z 0 - u ∈ Icc (-heptagonP) heptagonP := by
    constructor <;> linarith [hu.1, hu.2, hk₀.1, hk₀.2]
  have hx₂ : knotAngle z 2 - u ∈ Icc (-heptagonP) heptagonP := by
    constructor <;> linarith [hu.1, hu.2, hk₂.1, hk₂.2]
  have hx₃ : HeptagonRight.orientation z - u ∈ Icc 0 heptagonP := by
    constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
  unfold actualProjected projectedTriangle
  rw [h₁, h₂, h₃, green_add_int_period, green_add_int_period,
    green_near_zero _ _ hx₁, green_near_zero _ _ hx₂, green_eq_cell _ _ hx₃]
  norm_num only [Int.cast_ofNat]
  have hs₀ : Real.sin (knotAngle z 0 - u) = -Real.sin (u - knotAngle z 0) := by
    rw [show knotAngle z 0 - u = -(u - knotAngle z 0) by ring, Real.sin_neg]
  have hs₂ : Real.sin (knotAngle z 2 - u) = -Real.sin (u - knotAngle z 2) := by
    rw [show knotAngle z 2 - u = -(u - knotAngle z 2) by ring, Real.sin_neg]
  simp only [sub_lt_zero, hs₀, hs₂, Complex.ofReal_neg]
  by_cases h₀ : knotAngle z 0 < u <;> by_cases h₂ : knotAngle z 2 < u <;>
    simp [h₀, h₂, centralFunction] <;> ring

theorem actualProjected_negative {z : ℝ} (hz : RootSpecification z) (h : Fin 4)
    (u : ℝ) (hu : u ∈ Icc 0 heptagonL) :
    actualProjected z h (heptagonL - u) =
      centralFunction z (residualHarmonic h) (-u) +
      if knotAngle z 1 < u then
        -(Real.sin (heptagonAlpha z) : ℂ) * (heptagonP : ℂ) *
          phase ((residualHarmonic h : ℝ) * 4 * heptagonP) *
          (Real.sin (u - knotAngle z 1) : ℂ) else 0 := by
  have hP := twiceL
  have hk₀ := knotAngle_mem_half_cell hz 0
  have hk₂ := knotAngle_mem_half_cell hz 2
  have ht := HeptagonRight.orientation_in_strip hz.1.le hz.2.1.le
  have h₁ : HeptagonRight.orientation z + heptagonAlpha z - (heptagonL - u) =
      (knotAngle z 0 + u) + (2 : ℤ) * heptagonP := by
    norm_num [knotAngle]
    rw [← twiceL]
    ring
  have h₂ : HeptagonRight.orientation z - (heptagonL - u) = knotAngle z 2 + u := by
    dsimp [knotAngle]
    ring
  have h₃ : HeptagonRight.orientation z + Real.pi / 2 - (heptagonL - u) =
      (HeptagonRight.orientation z + u) + (3 : ℤ) * heptagonP := by
    norm_num
    unfold heptagonL heptagonP
    ring
  have hx₁ : knotAngle z 0 + u ∈ Icc 0 heptagonP := by
    constructor <;> linarith [hu.1, hu.2, hk₀.1, hk₀.2]
  have hx₂ : knotAngle z 2 + u ∈ Icc 0 heptagonP := by
    constructor <;> linarith [hu.1, hu.2, hk₂.1, hk₂.2]
  have hx₃ : HeptagonRight.orientation z + u ∈ Icc 0 (2 * heptagonP) := by
    constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
  unfold actualProjected projectedTriangle
  rw [h₁, h₂, h₃, green_add_int_period, green_add_int_period,
    green_eq_cell _ _ hx₁, green_eq_cell _ _ hx₂, green_near_period _ _ hx₃]
  norm_num only [Int.cast_ofNat]
  have hcond : heptagonP < HeptagonRight.orientation z + u ↔ knotAngle z 1 < u := by
    dsimp [knotAngle]
    constructor <;> intro h <;> linarith
  have harg : HeptagonRight.orientation z + u - heptagonP = u - knotAngle z 1 := by
    dsimp [knotAngle]
    ring
  have hphase : phase ((residualHarmonic h : ℝ) * 3 * heptagonP) *
      phase ((residualHarmonic h : ℝ) * heptagonP) =
      phase ((residualHarmonic h : ℝ) * 4 * heptagonP) := by
    rw [← ResidualTrig.phase_add]
    congr 1
    ring
  rw [hcond, harg]
  by_cases hc : knotAngle z 1 < u
  · simp only [if_pos hc]
    calc
      _ = centralFunction z (residualHarmonic h) (-u) +
          -(Real.sin (heptagonAlpha z) : ℂ) * (heptagonP : ℂ) *
            (phase ((residualHarmonic h : ℝ) * 3 * heptagonP) *
              phase ((residualHarmonic h : ℝ) * heptagonP)) *
            (Real.sin (u - knotAngle z 1) : ℂ) := by
              simp only [centralFunction, sub_neg_eq_add]
              ring
      _ = _ := by rw [hphase]
  · simp only [if_neg hc, sub_zero, add_zero, centralFunction, sub_neg_eq_add]

def mix (h : Fin 4) : ℂ := ResidualRecovery.symmetricMix (mixImag h : ℝ)
def jumpValue (z : ℝ) (h : Fin 4) (j : Fin 3) : ℂ :=
  CExpr.value (inputValues z) (jumpExpr h j)
def initialSlope (z : ℝ) (h : Fin 4) : ℂ :=
  CExpr.value (inputValues z) (centralDExpr h)

theorem mixExpr_value (z : ℝ) (h : Fin 4) :
    CExpr.value (inputValues z) (mixExpr h) = mix h := by
  rfl

theorem mix_add_star (h : Fin 4) : mix h + star (mix h) = 1 := by
  ext <;> norm_num [mix, ResidualRecovery.symmetricMix]

theorem jumpValue_formula {z : ℝ} (hz : RootSpecification z) (h : Fin 4) :
    jumpValue z h 0 = mix h * ((heptagonP : ℂ) *
      phase ((residualHarmonic h : ℝ) * 2 * heptagonP) / centralValue z (residualHarmonic h)) ∧
    jumpValue z h 1 = star (mix h * (-(Real.sin (heptagonAlpha z) : ℂ) *
      (heptagonP : ℂ) * phase ((residualHarmonic h : ℝ) * 4 * heptagonP) /
        centralValue z (residualHarmonic h))) ∧
    jumpValue z h 2 = mix h * (-(Real.cos (heptagonAlpha z) : ℂ) *
      (heptagonP : ℂ) / centralValue z (residualHarmonic h)) := by
  have hc : Expr.value (inputValues z) alphaUnitExpr.re = Real.cos (heptagonAlpha z) :=
    congrArg Complex.re (alphaUnit_phase z)
  have hs : Expr.value (inputValues z) alphaUnitExpr.im = Real.sin (heptagonAlpha z) :=
    congrArg Complex.im (alphaUnit_phase z)
  have h4 : (((4 * residualHarmonic h : ℕ) : ℝ) * heptagonL) =
      (residualHarmonic h : ℝ) * 2 * heptagonP := by
    push_cast
    rw [← twiceL]
    ring
  have h8 : (((8 * residualHarmonic h : ℕ) : ℝ) * heptagonL) =
      (residualHarmonic h : ℝ) * 4 * heptagonP := by
    push_cast
    rw [← twiceL]
    ring
  constructor
  · change CExpr.value (inputValues z) (mixExpr h * middleJumpExpr (residualHarmonic h)) = _
    rw [CExpr.value_mul, mixExpr_value, middleJumpExpr, CExpr.value_div,
      CExpr.value_mul, CExpr.value_real, qPower_value, h4, s0Expr_value hz]
    rfl
  constructor
  · change CExpr.value (inputValues z) ((mixExpr h * leftJumpExpr (residualHarmonic h)).conj) = _
    rw [CExpr.value_conj, CExpr.value_mul, mixExpr_value, leftJumpExpr,
      CExpr.value_div, CExpr.value_mul, CExpr.value_real, qPower_value,
      h8, s0Expr_value hz]
    simp only [Expr.value, hs, Complex.ofReal_mul, Complex.ofReal_neg]
    rfl
  · change CExpr.value (inputValues z) (mixExpr h * rightJumpExpr (residualHarmonic h)) = _
    rw [CExpr.value_mul, mixExpr_value, rightJumpExpr, CExpr.value_div,
      CExpr.value_real, s0Expr_value hz]
    simp only [Expr.value, hc, Complex.ofReal_mul, Complex.ofReal_neg]
    rfl

theorem initialSlope_formula {z : ℝ} (hz : RootSpecification z) (h : Fin 4) :
    initialSlope z h =
      mix h * (centralSlope z (residualHarmonic h) / centralValue z (residualHarmonic h)) -
      star (mix h) * star (centralSlope z (residualHarmonic h) /
        centralValue z (residualHarmonic h)) := by
  have hv : CExpr.value (inputValues z) (derivativeRatioExpr (residualHarmonic h)) =
      centralSlope z (residualHarmonic h) / centralValue z (residualHarmonic h) := by
    rw [derivativeRatioExpr, CExpr.value_div, s1Expr_value hz, s0Expr_value hz]
  have hr := congrArg Complex.re hv
  have hi := congrArg Complex.im hv
  change Expr.value (inputValues z) (derivativeRatioExpr (residualHarmonic h)).re = _ at hr
  change Expr.value (inputValues z) (derivativeRatioExpr (residualHarmonic h)).im = _ at hi
  apply Complex.ext <;>
    simp [initialSlope, centralDExpr, CExpr.value, Expr.value, hr, hi,
      mix, ResidualRecovery.symmetricMix, Complex.mul_re, Complex.mul_im] <;> ring

theorem central_mixed_identity {z : ℝ} (hz : RootSpecification z) (h : Fin 4) (u : ℝ) :
    mix h * (centralFunction z (residualHarmonic h) u / centralValue z (residualHarmonic h)) +
      star (mix h) * star (centralFunction z (residualHarmonic h) (-u) /
        centralValue z (residualHarmonic h)) =
      (Real.cos u : ℂ) + initialSlope z h * (Real.sin u : ℂ) := by
  have hA : centralValue z (residualHarmonic h) ≠ 0 := by
    rw [← s0Expr_value hz, ← actualProjected_center hz h]
    exact actualProjected_center_ne_zero hz h
  have hn (v : ℝ) : centralFunction z (residualHarmonic h) v /
      centralValue z (residualHarmonic h) = (Real.cos v : ℂ) +
        (centralSlope z (residualHarmonic h) / centralValue z (residualHarmonic h)) *
          (Real.sin v : ℂ) := by
    rw [centralFunction_eq]
    field_simp [hA]
  rw [hn u, hn (-u), initialSlope_formula hz]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    star_add, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
  have hm := mix_add_star h
  change mix h + star (mix h) = 1 at hm
  rw [Complex.star_def] at hm
  linear_combination (Real.cos u : ℂ) * hm

def actualMixedResidual (z : ℝ) (h : Fin 4) (u : ℝ) : ℂ :=
  mix h * (actualProjected z h (heptagonL + u) / centralValue z (residualHarmonic h)) +
    star (mix h) * star (actualProjected z h (heptagonL - u) /
      centralValue z (residualHarmonic h)) - phase (-((residualHarmonic h : ℝ) * u))

/-- A global formula on the positive half-cell, with genuine angle switches.
Each added term is the sine response to one derivative jump. -/
theorem actualMixedResidual_sines {z : ℝ} (hz : RootSpecification z) (h : Fin 4)
    (u : ℝ) (hu : u ∈ Icc 0 heptagonL) :
    actualMixedResidual z h u = (Real.cos u : ℂ) + initialSlope z h * (Real.sin u : ℂ) +
      (if knotAngle z 0 < u then jumpValue z h 0 * (Real.sin (u - knotAngle z 0) : ℂ) else 0) +
      (if knotAngle z 1 < u then jumpValue z h 1 * (Real.sin (u - knotAngle z 1) : ℂ) else 0) +
      (if knotAngle z 2 < u then jumpValue z h 2 * (Real.sin (u - knotAngle z 2) : ℂ) else 0) -
      phase (-((residualHarmonic h : ℝ) * u)) := by
  have hb := central_mixed_identity hz h u
  obtain ⟨h₀, h₁, h₂⟩ := jumpValue_formula hz h
  unfold actualMixedResidual
  rw [actualProjected_positive hz h u hu, actualProjected_negative hz h u hu]
  by_cases hc₀ : knotAngle z 0 < u <;>
    by_cases hc₁ : knotAngle z 1 < u <;>
    by_cases hc₂ : knotAngle z 2 < u <;>
    simp only [if_pos hc₀, if_neg hc₀, if_pos hc₁, if_neg hc₁, if_pos hc₂, if_neg hc₂,
      h₀, h₁, h₂, add_div, star_add, star_mul, star_div₀, star_neg,
      Complex.star_def, Complex.conj_ofReal, star_zero] at hb ⊢ <;>
    linear_combination hb

end Linderholm.BlochResidualIdentification
