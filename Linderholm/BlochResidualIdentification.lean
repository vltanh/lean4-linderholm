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
      Complex.div_re, Complex.div_im, Complex.normSq_apply, HeptagonRoot.U] at * <;>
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
    simp only [Nat.cast_ofNat]
  · change CExpr.value (inputValues z) (qExpr.powExpr 2 * tUnitExpr.conj) =
      phase (heptagonP - HeptagonRight.orientation z)
    rw [CExpr.value_mul, CExpr.value_conj, qPower_value, tUnit_phase hz]
    simp only [Nat.cast_ofNat, twiceL, phase_sub]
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
  simp only [tangentKnot, tangentKnotExpr, Expr.value_div, hr, hi, Real.tan_eq_sin_div_cos]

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

private theorem periodExpr_value (z : ℝ) :
    Expr.value (inputValues z) ResidualCoefficients.pExpr = heptagonP := by
  norm_num [ResidualCoefficients.pExpr, Expr.value, inputValues, heptagonP]

private theorem value_neg_expr (v : Fin 7 → ℝ) (a : Expr) :
    Expr.value v (-a) = -Expr.value v a := rfl

theorem greenAExpr_value (z : ℝ) (n : ℕ) :
    Expr.value (inputValues z) (greenAExpr n) = greenA n := by
  simp only [greenAExpr, Expr.value_div, Expr.value_mul, Expr.value_sub, Expr.value,
    qRe_value, qIm_value, periodExpr_value, Nat.cast_ofNat, Rat.cast_ofNat]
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
    simp only [greenBExpr, greenB, CExpr.value, Expr.value_div, Expr.value_mul, Expr.value_sub,
      value_neg_expr, Expr.value, qRe_value, qIm_value, periodExpr_value,
      Nat.cast_ofNat, Rat.cast_ofNat, twiceL, he, gap]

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
  decide +kernel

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
  exact (not_lt_of_ge hb.1) hl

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
    simp only [spreadMarginExpr, Expr.value_sub, Expr.value_mul, Expr.value, hv] at h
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
  by_cases hc₀ : knotAngle z 0 < u <;> by_cases hc₂ : knotAngle z 2 < u <;>
    simp [hc₀, hc₂, centralFunction] <;> ring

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
  simp only [hcond, harg]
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
    ring

def mix (h : Fin 4) : ℂ := ResidualRecovery.symmetricMix (mixImag h : ℝ)
def jumpValue (z : ℝ) (h : Fin 4) (j : Fin 3) : ℂ :=
  CExpr.value (inputValues z) (jumpExpr h j)
def initialSlope (z : ℝ) (h : Fin 4) : ℂ :=
  CExpr.value (inputValues z) (centralDExpr h)

theorem mixExpr_value (z : ℝ) (h : Fin 4) :
    CExpr.value (inputValues z) (mixExpr h) = mix h := by
  norm_num [mixExpr, mix, ResidualRecovery.symmetricMix, CExpr.value, Expr.value]

theorem mix_add_star (h : Fin 4) : mix h + star (mix h) = 1 := by
  apply Complex.ext <;> norm_num [mix, ResidualRecovery.symmetricMix]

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
    rw [periodExpr_value]
  constructor
  · change CExpr.value (inputValues z) ((mixExpr h * leftJumpExpr (residualHarmonic h)).conj) = _
    rw [CExpr.value_conj, CExpr.value_mul, mixExpr_value, leftJumpExpr,
      CExpr.value_div, CExpr.value_mul, CExpr.value_real, qPower_value,
      h8, s0Expr_value hz]
    simp only [Expr.value, hs, Complex.ofReal_mul, Complex.ofReal_neg]
    rw [periodExpr_value]
  · change CExpr.value (inputValues z) (mixExpr h * rightJumpExpr (residualHarmonic h)) = _
    rw [CExpr.value_mul, mixExpr_value, rightJumpExpr, CExpr.value_div,
      CExpr.value_real, s0Expr_value hz]
    simp only [Expr.value, hc, Complex.ofReal_mul, Complex.ofReal_neg]
    rw [periodExpr_value]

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
  simp only [initialSlope, centralDExpr, CExpr.value, Expr.value_add, Expr.value_mul,
    Expr.value, hr, hi, Rat.cast_ofNat]
  apply Complex.ext <;>
    simp only [mix, ResidualRecovery.symmetricMix, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Rat.cast_zero] <;> ring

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
    field_simp [hA] <;> ring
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
    simp [hc₀, hc₁, hc₂, h₀, h₁, h₂, add_div, star_add, star_mul, star_div₀, star_neg,
      Complex.star_def, Complex.conj_ofReal, ← Complex.sin_conj] at hb ⊢ <;>
    linear_combination hb

theorem angleRe_value {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    Expr.value (inputValues z) (angleUnitExpr j).re = Real.cos (knotAngle z j) :=
  congrArg Complex.re (angleUnit_phase hz j)

theorem angleIm_value {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    Expr.value (inputValues z) (angleUnitExpr j).im = Real.sin (knotAngle z j) :=
  congrArg Complex.im (angleUnit_phase hz j)

theorem value_one (z : ℝ) : CExpr.value (inputValues z) (1 : CExpr) = 1 := CExpr.value_one _

/-- The recurrence used by the exact coefficient evaluator is precisely the
finite sum of sine responses to the preceding switches. -/
theorem coefficient_interpolant_sines {z : ℝ} (hz : RootSpecification z)
    (h piece : Fin 4) (u : ℝ) :
    coefficientC z h piece * (Real.cos u : ℂ) +
      coefficientD z h piece * (Real.sin u : ℂ) =
      (Real.cos u : ℂ) + initialSlope z h * (Real.sin u : ℂ) +
        ∑ j : Fin 3, if j.val < piece.val then
          jumpValue z h j * (Real.sin (u - knotAngle z j) : ℂ) else 0 := by
  fin_cases piece <;>
    norm_num [coefficientC, coefficientD, cExpr, dCoefficientExpr,
      CExpr.value_sub, CExpr.value_add, CExpr.value_mul, CExpr.value_real,
      value_one, angleRe_value hz, angleIm_value hz,
      jumpValue, initialSlope, Fin.sum_univ_succ, Real.sin_sub] <;>
    push_cast <;> ring

theorem naturalPiece_angle {z : ℝ} (hz : RootSpecification z)
    (u : ℝ) (hu : u ∈ Icc 0 heptagonL) :
    naturalPiece z (Real.tan u) =
      if u ≤ knotAngle z 0 then 0 else
      if u ≤ knotAngle z 1 then 1 else
      if u ≤ knotAngle z 2 then 2 else 3 := by
  have huI : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hu.1, Real.pi_pos], hu.2.trans_lt heptagonL_lt_pi_div_two⟩
  have he (j : Fin 3) : Real.tan u ≤ tangentKnot z j ↔ u ≤ knotAngle z j := by
    rw [tangentKnot_eq hz]
    exact Real.strictMonoOn_tan.le_iff_le huI (knotAngle_mem_tan_domain hz j)
  simp only [naturalPiece, he]

/-- The actual Fourier residual equals the certified trigonometric
polynomial on every one of the four true pieces.  No interpolation
identity remains a hypothesis. -/
theorem actualMixedResidual_eq_positive {z : ℝ} (hz : RootSpecification z)
    (h : Fin 4) (u : ℝ) (hu : u ∈ Icc 0 heptagonL) :
    actualMixedResidual z h u = positiveResidual z h u := by
  have hord := knotAngle_order hz
  rw [actualMixedResidual_sines hz h u hu]
  change _ = coefficientC z h (naturalPiece z (Real.tan u)) * (Real.cos u : ℂ) +
    coefficientD z h (naturalPiece z (Real.tan u)) * (Real.sin u : ℂ) -
      phase (-((residualHarmonic h : ℝ) * u))
  rw [coefficient_interpolant_sines hz, naturalPiece_angle hz u hu]
  by_cases h₀ : u ≤ knotAngle z 0
  · have hn₀ : ¬knotAngle z 0 < u := not_lt_of_ge h₀
    have hn₁ : ¬knotAngle z 1 < u := by linarith [hord.1]
    have hn₂ : ¬knotAngle z 2 < u := by linarith [hord.1, hord.2]
    simp [h₀, hn₀, hn₁, hn₂, Fin.sum_univ_succ]
  by_cases h₁ : u ≤ knotAngle z 1
  · have hp₀ : knotAngle z 0 < u := lt_of_not_ge h₀
    have hn₁ : ¬knotAngle z 1 < u := not_lt_of_ge h₁
    have hn₂ : ¬knotAngle z 2 < u := by linarith [hord.2]
    simp [h₀, h₁, hp₀, hn₁, hn₂, Fin.sum_univ_succ]
  by_cases h₂ : u ≤ knotAngle z 2
  · have hp₀ : knotAngle z 0 < u := lt_of_not_ge h₀
    have hp₁ : knotAngle z 1 < u := lt_of_not_ge h₁
    have hn₂ : ¬knotAngle z 2 < u := not_lt_of_ge h₂
    simp [h₀, h₁, h₂, hp₀, hp₁, hn₂, Fin.sum_univ_succ] <;> ring
  · have hp₀ : knotAngle z 0 < u := lt_of_not_ge h₀
    have hp₁ : knotAngle z 1 < u := lt_of_not_ge h₁
    have hp₂ : knotAngle z 2 < u := lt_of_not_ge h₂
    simp [h₀, h₁, h₂, hp₀, hp₁, hp₂, Fin.sum_univ_succ] <;> ring

theorem actualMixedResidual_neg (z : ℝ) (h : Fin 4) (u : ℝ) :
    actualMixedResidual z h (-u) = star (actualMixedResidual z h u) := by
  have hp : phase (-((residualHarmonic h : ℝ) * (-u))) =
      star (phase (-((residualHarmonic h : ℝ) * u))) := by
    rw [← BlochGreen.phase_neg]
    congr 1
    ring
  simp only [actualMixedResidual, ← sub_eq_add_neg, sub_neg_eq_add,
    star_sub, star_add, star_mul, star_star, hp]
  ring

theorem actualMixedResidual_eq_cellResidual {z : ℝ} (hz : RootSpecification z)
    (h : Fin 4) (u : ℝ) (hu : |u| ≤ heptagonL) :
    actualMixedResidual z h u = cellResidual z h u := by
  by_cases hu₀ : 0 ≤ u
  · rw [cellResidual, if_pos hu₀]
    exact actualMixedResidual_eq_positive hz h u
      ⟨hu₀, by simpa only [abs_of_nonneg hu₀] using hu⟩
  · rw [cellResidual, if_neg hu₀]
    have hn : -u ∈ Icc 0 heptagonL :=
      ⟨by linarith, by simpa only [abs_of_neg (lt_of_not_ge hu₀)] using hu⟩
    have h := actualMixedResidual_neg z h (-u)
    rw [neg_neg] at h
    rw [h, actualMixedResidual_eq_positive hz _ (-u) hn]

/-- The sixteen finite positivity certificates now bound the true Fourier
Green residual, with the actual aspect root and the actual switch angles. -/
theorem actual_kernel_residual_cell_bound {z : ℝ} (hz : RootSpecification z)
    (h : Fin 4) (u : ℝ) (hu : |u| ≤ heptagonL) :
    ‖actualMixedResidual z h u‖ ≤ (residualAmplitude h : ℝ) * Real.sin (7 * |u|) := by
  rw [actualMixedResidual_eq_cellResidual hz h u hu]
  exact true_residual_cell_bound hz h u hu

theorem actualProjected_shift (z : ℝ) (h : Fin 4) (θ : ℝ) (j : ℤ) :
    actualProjected z h (θ + (j : ℝ) * heptagonP) =
      phase (-((residualHarmonic h : ℝ) * (j : ℝ) * heptagonP)) * actualProjected z h θ :=
  projectedTriangle_shift _ _ _ _ _ _

theorem actualMixedResidual_shift (z : ℝ) (h : Fin 4) (u : ℝ) (j : ℤ) :
    actualMixedResidual z h (u + (j : ℝ) * heptagonP) =
      phase (-((residualHarmonic h : ℝ) * (j : ℝ) * heptagonP)) *
        actualMixedResidual z h u := by
  have h₁ : heptagonL + (u + (j : ℝ) * heptagonP) =
      (heptagonL + u) + (j : ℝ) * heptagonP := by ring
  have h₂ : heptagonL - (u + (j : ℝ) * heptagonP) =
      (heptagonL - u) + ((-j : ℤ) : ℝ) * heptagonP := by push_cast; ring
  have hphase : phase (-((residualHarmonic h : ℝ) * (u + (j : ℝ) * heptagonP))) =
      phase (-((residualHarmonic h : ℝ) * (j : ℝ) * heptagonP)) *
        phase (-((residualHarmonic h : ℝ) * u)) := by
    rw [← ResidualTrig.phase_add]
    congr 1
    ring
  unfold actualMixedResidual
  rw [h₁, h₂, actualProjected_shift, actualProjected_shift, hphase]
  have he : -((residualHarmonic h : ℝ) * ((-j : ℤ) : ℝ) * heptagonP) =
      (residualHarmonic h : ℝ) * (j : ℝ) * heptagonP := by push_cast; ring
  rw [he]
  simp only [mul_div_assoc, star_mul, ← BlochGreen.phase_neg]
  ring

theorem actualMixedResidual_norm_periodic (z : ℝ) (h : Fin 4) :
    Function.Periodic (fun u => ‖actualMixedResidual z h u‖) heptagonP := by
  intro u
  change ‖actualMixedResidual z h (u + heptagonP)‖ = ‖actualMixedResidual z h u‖
  have he := actualMixedResidual_shift z h u 1
  norm_num only [Int.cast_one, mul_one, one_mul] at he
  rw [he, norm_mul, ResidualRecovery.phase_norm, one_mul]

theorem abs_sin_seven_periodic :
    Function.Periodic (fun u : ℝ => |Real.sin (7 * u)|) heptagonP := by
  intro u
  change |Real.sin (7 * (u + heptagonP))| = |Real.sin (7 * u)|
  have he : 7 * (u + heptagonP) = 7 * u + Real.pi := by unfold heptagonP; ring
  rw [he, Real.sin_add_pi, abs_neg]

theorem sin_abs_on_cell {u : ℝ} (hu : |u| ≤ heptagonL) :
    Real.sin (7 * |u|) = |Real.sin (7 * u)| := by
  have hnon : 0 ≤ Real.sin (7 * |u|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by unfold heptagonL at hu; linarith [Real.pi_pos])
  by_cases hu₀ : 0 ≤ u
  · rw [abs_of_nonneg hu₀] at hnon ⊢
    exact (abs_of_nonneg hnon).symm
  · have hu₀' : u < 0 := lt_of_not_ge hu₀
    rw [abs_of_neg hu₀', mul_neg, Real.sin_neg] at hnon ⊢
    exact (abs_of_nonpos (by linarith : Real.sin (7 * u) ≤ 0)).symm

/-- Bloch periodicity extends the certified cell estimate to the whole
real line.  This is the bound used under an arbitrary curvature integral. -/
theorem actual_kernel_residual_bound {z : ℝ} (hz : RootSpecification z)
    (h : Fin 4) (u : ℝ) :
    ‖actualMixedResidual z h u‖ ≤ (residualAmplitude h : ℝ) * |Real.sin (7 * u)| := by
  have hp : 0 < heptagonP := by unfold heptagonP; positivity
  obtain ⟨j, hj, _⟩ := existsUnique_add_zsmul_mem_Ioc hp u (-heptagonL)
  rw [zsmul_eq_mul] at hj
  let v : ℝ := u + (j : ℝ) * heptagonP
  have hv : |v| ≤ heptagonL := by
    rw [abs_le]
    have hP := twiceL
    exact ⟨hj.1.le, by dsimp [v]; linarith [hj.2]⟩
  have hbound := actual_kernel_residual_cell_bound hz h v hv
  rw [sin_abs_on_cell hv] at hbound
  have hnorm := (actualMixedResidual_norm_periodic z h).int_mul j u
  have hsin := abs_sin_seven_periodic.int_mul j u
  change ‖actualMixedResidual z h v‖ = ‖actualMixedResidual z h u‖ at hnorm
  change |Real.sin (7 * v)| = |Real.sin (7 * u)| at hsin
  rwa [hnorm, hsin] at hbound

def globalResidual (z : ℝ) (h : Fin 4) (θ : ℝ) : ℂ :=
  phase (-((residualHarmonic h : ℝ) * heptagonL)) * actualMixedResidual z h (θ - heptagonL)

theorem globalResidual_bound {z : ℝ} (hz : RootSpecification z) (h : Fin 4) (θ : ℝ) :
    ‖globalResidual z h θ‖ ≤ (residualAmplitude h : ℝ) * |Real.cos (7 * θ)| := by
  have he : 7 * (θ - heptagonL) = 7 * θ - Real.pi / 2 := by unfold heptagonL; ring
  have h := actual_kernel_residual_bound hz h (θ - heptagonL)
  rw [he, Real.sin_sub_pi_div_two, abs_neg] at h
  simpa only [globalResidual, norm_mul, ResidualRecovery.phase_norm, one_mul] using h

def actualReflectedProjected (z : ℝ) (h : Fin 4) (θ : ℝ) : ℂ :=
  projectedTriangle (residualHarmonic h) (residual_gap_pos h).ne'
    (heptagonL - HeptagonRight.orientation z) (Real.pi / 2 - heptagonAlpha z) θ

theorem actualReflectedProjected_reflection (z : ℝ) (h : Fin 4) (u : ℝ) :
    actualReflectedProjected z h (heptagonL + u) =
      phase ((residualHarmonic h : ℝ) * 3 * heptagonP) *
        star (actualProjected z h (heptagonL - u)) :=
  projectedTriangle_reflection (residual_frequency_range h).1 (residual_frequency_range h).2
    (residual_gap_pos h).ne' _ _ _

def multiplierPlus (z : ℝ) (h : Fin 4) : ℂ :=
  actualProjected z h heptagonL * phase ((residualHarmonic h : ℝ) * heptagonL)

def multiplierMinus (z : ℝ) (h : Fin 4) : ℂ :=
  actualReflectedProjected z h heptagonL * phase ((residualHarmonic h : ℝ) * heptagonL)

theorem multipliers_norm (z : ℝ) (h : Fin 4) :
    ‖multiplierPlus z h‖ = ‖actualProjected z h heptagonL‖ ∧
      ‖multiplierMinus z h‖ = ‖actualProjected z h heptagonL‖ := by
  have he := actualReflectedProjected_reflection z h 0
  simp only [add_zero, sub_zero] at he
  constructor <;> simp [multiplierPlus, multiplierMinus, he,
    norm_mul, ResidualRecovery.phase_norm]

theorem phase_ne_zero (u : ℝ) : phase u ≠ 0 := by
  have hn := ResidualRecovery.phase_norm u
  intro hz
  rw [hz, norm_zero] at hn
  norm_num at hn

theorem phase_inv (u : ℝ) : (phase u)⁻¹ = phase (-u) := by
  calc
    (phase u)⁻¹ = (phase (-u) * phase u) * (phase u)⁻¹ := by
      rw [BlochGreen.phase_neg_mul, one_mul]
    _ = phase (-u) := by rw [mul_assoc, mul_inv_cancel₀ (phase_ne_zero u), mul_one]

theorem divide_by_phase (A B : ℂ) (u : ℝ) :
    B / (A * phase u) = phase (-u) * (B / A) := by
  simp only [div_eq_mul_inv, mul_inv_rev, phase_inv]
  ring

theorem cancel_phase_division (A B : ℂ) (u : ℝ) :
    (phase u * B) / (phase u * A) = B / A := by
  calc
    _ = (phase u * (phase u)⁻¹) * (B * A⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [mul_inv_cancel₀ (phase_ne_zero u), one_mul]; rfl

/-- In the original angle coordinate the residual is exactly the two
normalized projected triangle kernels minus the target Fourier character. -/
theorem globalResidual_formula {z : ℝ} (hz : RootSpecification z) (h : Fin 4) (θ : ℝ) :
    globalResidual z h θ =
      mix h * actualProjected z h θ / multiplierPlus z h +
        (1 - mix h) * actualReflectedProjected z h θ / multiplierMinus z h -
          phase (-((residualHarmonic h : ℝ) * θ)) := by
  have hcenter : centralValue z (residualHarmonic h) = actualProjected z h heptagonL := by
    rw [actualProjected_center hz h, s0Expr_value hz]
  have hm : 1 - mix h = star (mix h) := by
    linear_combination -(mix_add_star h)
  have hreflect := actualReflectedProjected_reflection z h (θ - heptagonL)
  have hreflect₀ := actualReflectedProjected_reflection z h 0
  rw [show heptagonL + (θ - heptagonL) = θ by ring] at hreflect
  simp only [add_zero, sub_zero] at hreflect₀
  have hphase : phase (-((residualHarmonic h : ℝ) * heptagonL)) *
      phase (-((residualHarmonic h : ℝ) * (θ - heptagonL))) =
      phase (-((residualHarmonic h : ℝ) * θ)) := by
    rw [← ResidualTrig.phase_add]
    congr 1
    ring
  have hp : actualProjected z h θ / multiplierPlus z h =
      phase (-((residualHarmonic h : ℝ) * heptagonL)) *
        (actualProjected z h θ / actualProjected z h heptagonL) :=
    divide_by_phase _ _ _
  have hminus : actualReflectedProjected z h θ / multiplierMinus z h =
      phase (-((residualHarmonic h : ℝ) * heptagonL)) *
        star (actualProjected z h (heptagonL - (θ - heptagonL)) /
          actualProjected z h heptagonL) := by
    unfold multiplierMinus
    rw [divide_by_phase, hreflect, hreflect₀, cancel_phase_division, star_div₀]
  calc
    globalResidual z h θ =
        mix h * (phase (-((residualHarmonic h : ℝ) * heptagonL)) *
          (actualProjected z h θ / actualProjected z h heptagonL)) +
        star (mix h) * (phase (-((residualHarmonic h : ℝ) * heptagonL)) *
          star (actualProjected z h (heptagonL - (θ - heptagonL)) /
            actualProjected z h heptagonL)) -
        phase (-((residualHarmonic h : ℝ) * θ)) := by
      unfold globalResidual actualMixedResidual
      rw [hcenter, show heptagonL + (θ - heptagonL) = θ by ring,
        mul_sub, mul_add, hphase]
      ring
    _ = _ := by rw [← hp, ← hminus, hm]; ring

end Linderholm.BlochResidualIdentification
