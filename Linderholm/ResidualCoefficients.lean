module

public import Linderholm.ResidualTrig
public import Linderholm.HeptagonEnclosures

@[expose] public section

/-!
# Enclosures of the actual reflected interpolation coefficients

The component enclosures use exact rational checks for the expressions in
(B5), (B11), and (B13), with inputs given by pi, sine, cosine, and the aspect
root. Pairs of real expressions implement the complex field operations.
The jump phases are q^(8*n), q^(4*n), and 1 because p = 2*L.
-/

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Linderholm.ResidualCoefficients

open Linderholm.IntervalCertificate Linderholm.Certificate

/-- Complex arithmetic syntax using the already proved real interval evaluator. -/
structure CExpr where
  re : Expr
  im : Expr
  deriving DecidableEq

namespace CExpr

def real (x : Expr) : CExpr := ⟨x, 0⟩
def add (x y : CExpr) : CExpr := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : CExpr) : CExpr := ⟨-x.re, -x.im⟩
def mul (x y : CExpr) : CExpr :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : CExpr) : CExpr := ⟨x.re, -x.im⟩
def div (x y : CExpr) : CExpr :=
  let d := y.re * y.re + y.im * y.im
  ⟨(x.re * y.re + x.im * y.im) / d,
    (x.im * y.re - x.re * y.im) / d⟩

instance (n : ℕ) : OfNat CExpr n := ⟨real (.const n)⟩
instance : Add CExpr := ⟨add⟩
instance : Neg CExpr := ⟨neg⟩
instance : Sub CExpr := ⟨fun x y => add x (neg y)⟩
instance : Mul CExpr := ⟨mul⟩
instance : Div CExpr := ⟨div⟩

def value (v : Fin 7 → ℝ) (x : CExpr) : ℂ :=
  ⟨Expr.value v x.re, Expr.value v x.im⟩

theorem value_real (v : Fin 7 → ℝ) (x : Expr) :
    value v (real x) = (Expr.value v x : ℂ) := by
  apply Complex.ext <;> simp [value, real, Expr.value]

@[simp] theorem value_one (v : Fin 7 → ℝ) : value v 1 = 1 := by
  change value v (real (.const 1)) = 1
  norm_num [value_real, Expr.value]

theorem value_add (v : Fin 7 → ℝ) (x y : CExpr) :
    value v (x + y) = value v x + value v y := by
  change value v (add x y) = _
  apply Complex.ext <;> simp [value, add, Expr.value]

theorem value_neg (v : Fin 7 → ℝ) (x : CExpr) :
    value v (-x) = -value v x := by
  change value v (neg x) = _
  apply Complex.ext <;> simp [value, neg, Expr.value]

theorem value_sub (v : Fin 7 → ℝ) (x y : CExpr) :
    value v (x - y) = value v x - value v y := by
  change value v (add x (neg y)) = _
  apply Complex.ext <;> simp [value, add, neg, Expr.value, sub_eq_add_neg]

theorem value_mul (v : Fin 7 → ℝ) (x y : CExpr) :
    value v (x * y) = value v x * value v y := by
  change value v (mul x y) = _
  apply Complex.ext <;>
    simp [value, mul, Expr.value, Complex.mul_re, Complex.mul_im]

theorem value_conj (v : Fin 7 → ℝ) (x : CExpr) :
    value v (conj x) = star (value v x) := by
  apply Complex.ext <;> simp [value, conj, Expr.value]

theorem value_div (v : Fin 7 → ℝ) (x y : CExpr) :
    value v (x / y) = value v x / value v y := by
  change value v (div x y) = _
  apply Complex.ext <;>
    simp [value, div, Expr.value, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, div_eq_mul_inv] <;> ring

/-- Repeated squaring keeps the exact rational expression trees small. -/
def powExpr (x : CExpr) (n : ℕ) : CExpr :=
  if n = 0 then 1 else if n = 1 then x else
    let y := powExpr x (n / 2)
    if n % 2 = 0 then y * y else y * y * x
termination_by n
decreasing_by omega

theorem value_powExpr (v : Fin 7 → ℝ) (x : CExpr) (n : ℕ) :
    value v (powExpr x n) = value v x ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h0 : n = 0
      · subst n
        simp [powExpr]
      by_cases h1 : n = 1
      · subst n
        simp [powExpr]
      have hlt : n / 2 < n := by omega
      have hi := ih (n / 2) hlt
      rw [powExpr]
      simp only [h0, h1, if_false]
      split_ifs with heven
      · rw [value_mul, hi, ← pow_add]
        congr 1
        omega
      · rw [value_mul, value_mul, hi, ← pow_add, ← pow_succ]
        congr 1
        omega

end CExpr

/-! ## Actual root inputs and their radical intervals -/

def uBox : Interval :=
  ⟨150027113486473251660 / 10 ^ 20, 150027113486473252407 / 10 ^ 20⟩
def vBox : Interval :=
  ⟨81889426119408529038 / 10 ^ 20, 81889426119408530837 / 10 ^ 20⟩

def inputBoxes : Fin 7 → Interval :=
  ![HeptagonEnclosures.pi20Box, HeptagonEnclosures.sinBox,
    HeptagonEnclosures.cosBox, HeptagonEnclosures.rootBox,
    uBox, vBox, Interval.point 0]

def inputValues (z : ℝ) : Fin 7 → ℝ :=
  ![Real.pi, Real.sin heptagonL, Real.cos heptagonL, z,
    HeptagonRoot.U z, HeptagonRoot.V z, 0]

def baseBoxes : Fin 7 → Interval :=
  ![HeptagonEnclosures.pi20Box, HeptagonEnclosures.sinBox,
    HeptagonEnclosures.cosBox, HeptagonEnclosures.rootBox,
    Interval.point 0, Interval.point 0, Interval.point 0]

def baseValues (z : ℝ) : Fin 7 → ℝ :=
  ![Real.pi, Real.sin heptagonL, Real.cos heptagonL, z, 0, 0, 0]

theorem base_values_contained {z : ℝ} (hz : RootSpecification z) :
    ∀ j, (baseBoxes j).Contains (baseValues z j) := by
  intro j
  fin_cases j
  · exact HeptagonEnclosures.pi_contains
  · exact HeptagonEnclosures.sin_contains
  · exact HeptagonEnclosures.cos_contains
  · exact hz.enclosed
  all_goals simpa [baseBoxes, baseValues] using Interval.point_contains 0

theorem radical_checks :
    Expr.safe baseBoxes HeptagonEnclosures.uSquaredExpr = true ∧
    Expr.safe baseBoxes HeptagonEnclosures.vSquaredExpr = true ∧
    0 ≤ uBox.lower ∧ 0 ≤ uBox.upper ∧
    uBox.lower ^ 2 ≤ (Expr.bounds baseBoxes HeptagonEnclosures.uSquaredExpr).lower ∧
    (Expr.bounds baseBoxes HeptagonEnclosures.uSquaredExpr).upper ≤ uBox.upper ^ 2 ∧
    0 ≤ vBox.lower ∧ 0 ≤ vBox.upper ∧
    vBox.lower ^ 2 ≤ (Expr.bounds baseBoxes HeptagonEnclosures.vSquaredExpr).lower ∧
    (Expr.bounds baseBoxes HeptagonEnclosures.vSquaredExpr).upper ≤ vBox.upper ^ 2 := by
  decide +kernel

theorem u_contained {z : ℝ} (hz : RootSpecification z) :
    uBox.Contains (HeptagonRoot.U z) := by
  have h := Expr.bounds_sound baseBoxes (baseValues z) (base_values_contained hz)
    HeptagonEnclosures.uSquaredExpr radical_checks.1
  have he : Expr.value (baseValues z) HeptagonEnclosures.uSquaredExpr = 1 + z ^ 2 := by
    simp [Expr.value, baseValues, HeptagonEnclosures.uSquaredExpr, pow_two]
  rw [he] at h
  obtain ⟨_, _, hl, hu, hls, hus, _⟩ := radical_checks
  exact HeptagonEnclosures.sqrt_contains h hl hu hls hus

theorem v_contained {z : ℝ} (hz : RootSpecification z) :
    vBox.Contains (HeptagonRoot.V z) := by
  have h := Expr.bounds_sound baseBoxes (baseValues z) (base_values_contained hz)
    HeptagonEnclosures.vSquaredExpr radical_checks.2.1
  have he : Expr.value (baseValues z) HeptagonEnclosures.vSquaredExpr =
      z ^ 2 - 2 * heptagonD * z + heptagonA₇ := by
    rw [HeptagonRoot.d_double_angle]
    norm_num [Expr.value, baseValues, HeptagonEnclosures.vSquaredExpr,
      HeptagonEnclosures.dExpr, HeptagonEnclosures.aExpr, heptagonA₇] <;> ring
  rw [he] at h
  obtain ⟨_, _, _, _, _, _, hl, hu, hls, hus⟩ := radical_checks
  exact HeptagonEnclosures.sqrt_contains h hl hu hls hus

theorem input_values_contained {z : ℝ} (hz : RootSpecification z) :
    ∀ j, (inputBoxes j).Contains (inputValues z j) := by
  intro j
  fin_cases j
  · exact HeptagonEnclosures.pi_contains
  · exact HeptagonEnclosures.sin_contains
  · exact HeptagonEnclosures.cos_contains
  · exact hz.enclosed
  · exact u_contained hz
  · exact v_contained hz
  · simpa [inputBoxes, inputValues] using Interval.point_contains 0

/-! ## Equations (B5), (B11), (B13) as explicit complex field expressions -/

def qExpr : CExpr := ⟨.var 2, .var 1⟩
def pExpr : Expr := .var 0 / 7

def alphaUnitExpr : CExpr :=
  (⟨1, .var 3⟩ : CExpr) / CExpr.real (.var 4)

def dExpr : Expr := 2 * Expr.var 1 * (qExpr.powExpr 4).im
def eExpr : Expr := 2 * Expr.var 1 * (qExpr.powExpr 4).re

def tUnitExpr : CExpr :=
  (⟨Expr.var 3 - dExpr, eExpr⟩ : CExpr) / CExpr.real (.var 5)

def angleUnitExpr : Fin 3 → CExpr :=
  ![tUnitExpr * alphaUnitExpr * (qExpr.powExpr 5).conj,
    qExpr.powExpr 2 * tUnitExpr.conj,
    tUnitExpr * qExpr.conj]

def greenAExpr (n : ℕ) : Expr :=
  pExpr * (qExpr.powExpr 2).im /
    (2 * ((qExpr.powExpr 2).re - (qExpr.powExpr (2 * n)).re))

def greenBExpr (n : ℕ) : CExpr :=
  ⟨-pExpr / 2,
    pExpr * (qExpr.powExpr (2 * n)).im /
      (2 * ((qExpr.powExpr 2).re - (qExpr.powExpr (2 * n)).re))⟩

def greenExpr (n : ℕ) (v : CExpr) : CExpr :=
  CExpr.real (greenAExpr n * v.re) + greenBExpr n * CExpr.real v.im

def greenDerivativeExpr (n : ℕ) (v : CExpr) : CExpr :=
  CExpr.real (-(greenAExpr n) * v.im) + greenBExpr n * CExpr.real v.re

def s0Expr (n : ℕ) : CExpr :=
  -(qExpr.powExpr (4 * n)) * greenExpr n (angleUnitExpr 0) +
    CExpr.real alphaUnitExpr.re * greenExpr n (angleUnitExpr 2) +
    CExpr.real alphaUnitExpr.im * qExpr.powExpr (6 * n) * greenExpr n tUnitExpr

def s1Expr (n : ℕ) : CExpr :=
  qExpr.powExpr (4 * n) * greenDerivativeExpr n (angleUnitExpr 0) -
    CExpr.real alphaUnitExpr.re * greenDerivativeExpr n (angleUnitExpr 2) -
    CExpr.real alphaUnitExpr.im * qExpr.powExpr (6 * n) * greenDerivativeExpr n tUnitExpr

def derivativeRatioExpr (n : ℕ) : CExpr := s1Expr n / s0Expr n
def leftJumpExpr (n : ℕ) : CExpr :=
  CExpr.real (-alphaUnitExpr.im * pExpr) * qExpr.powExpr (8 * n) / s0Expr n
def middleJumpExpr (n : ℕ) : CExpr :=
  CExpr.real pExpr * qExpr.powExpr (4 * n) / s0Expr n
def rightJumpExpr (n : ℕ) : CExpr :=
  CExpr.real (-alphaUnitExpr.re * pExpr) / s0Expr n

def mixImag : Fin 4 → ℚ := ![-13 / 20, 7 / 20, -23 / 4, -14]
def mixExpr (h : Fin 4) : CExpr := ⟨Expr.const (1 / 2), Expr.const (mixImag h)⟩

def jumpExpr (h : Fin 4) : Fin 3 → CExpr :=
  let n := residualHarmonic h
  ![mixExpr h * middleJumpExpr n,
    (mixExpr h * leftJumpExpr n).conj,
    mixExpr h * rightJumpExpr n]

def centralDExpr (h : Fin 4) : CExpr :=
  let b := derivativeRatioExpr (residualHarmonic h)
  ⟨0, b.im + 2 * Expr.const (mixImag h) * b.re⟩

def cExpr (h : Fin 4) : Fin 4 → CExpr :=
  let c₁ := (1 : CExpr) - jumpExpr h 0 * CExpr.real (angleUnitExpr 0).im
  let c₂ := c₁ - jumpExpr h 1 * CExpr.real (angleUnitExpr 1).im
  let c₃ := c₂ - jumpExpr h 2 * CExpr.real (angleUnitExpr 2).im
  ![1, c₁, c₂, c₃]

def dCoefficientExpr (h : Fin 4) : Fin 4 → CExpr :=
  let d₀ := centralDExpr h
  let d₁ := d₀ + jumpExpr h 0 * CExpr.real (angleUnitExpr 0).re
  let d₂ := d₁ + jumpExpr h 1 * CExpr.real (angleUnitExpr 1).re
  let d₃ := d₂ + jumpExpr h 2 * CExpr.real (angleUnitExpr 2).re
  ![d₀, d₁, d₂, d₃]

def coefficientC (z : ℝ) (h piece : Fin 4) : ℂ :=
  CExpr.value (inputValues z) (cExpr h piece)
def coefficientD (z : ℝ) (h piece : Fin 4) : ℂ :=
  CExpr.value (inputValues z) (dCoefficientExpr h piece)

theorem qExpr_value (z : ℝ) :
    CExpr.value (inputValues z) qExpr = ResidualTrig.phase heptagonL := by
  rfl

theorem qPower_value (z : ℝ) (n : ℕ) :
    CExpr.value (inputValues z) (qExpr.powExpr n) =
      ResidualTrig.phase ((n : ℝ) * heptagonL) := by
  rw [CExpr.value_powExpr, qExpr_value, ResidualTrig.phase_nat_mul]

theorem alphaUnit_value (z : ℝ) :
    CExpr.value (inputValues z) alphaUnitExpr =
      (⟨1, z⟩ : ℂ) / (HeptagonRoot.U z : ℂ) := by
  rw [alphaUnitExpr, CExpr.value_div, CExpr.value_real]
  have h : CExpr.value (inputValues z) ⟨1, .var 3⟩ = (⟨1, z⟩ : ℂ) := by
    apply Complex.ext <;> norm_num [CExpr.value, Expr.value, inputValues]
  rw [h]
  simp [Expr.value, inputValues]

theorem dExpr_value (z : ℝ) :
    Expr.value (inputValues z) dExpr = heptagonD := by
  have hq := congrArg Complex.im (qPower_value z 4)
  change Expr.value (inputValues z) (qExpr.powExpr 4).im =
    Real.sin ((4 : ℝ) * heptagonL) at hq
  simp only [dExpr, Expr.value]
  rw [hq]
  change 2 * Real.sin heptagonL * Real.sin (4 * heptagonL) = heptagonD
  have ha : 4 * heptagonL = 2 * heptagonP := by
    unfold heptagonL heptagonP
    ring
  rw [ha]
  rfl

theorem eExpr_value (z : ℝ) :
    Expr.value (inputValues z) eExpr = heptagonE := by
  have hq := congrArg Complex.re (qPower_value z 4)
  change Expr.value (inputValues z) (qExpr.powExpr 4).re =
    Real.cos ((4 : ℝ) * heptagonL) at hq
  simp only [eExpr, Expr.value]
  rw [hq]
  change 2 * Real.sin heptagonL * Real.cos (4 * heptagonL) = heptagonE
  have ha : 4 * heptagonL = 2 * heptagonP := by
    unfold heptagonL heptagonP
    ring
  rw [ha]
  rfl

theorem tUnit_value (z : ℝ) :
    CExpr.value (inputValues z) tUnitExpr =
      (⟨z - heptagonD, heptagonE⟩ : ℂ) / (HeptagonRoot.V z : ℂ) := by
  rw [tUnitExpr, CExpr.value_div, CExpr.value_real]
  congr 1
  apply Complex.ext
  · change z - Expr.value (inputValues z) dExpr = z - heptagonD
    rw [dExpr_value]
  · change Expr.value (inputValues z) eExpr = heptagonE
    exact eExpr_value z

/-- Exact switch interpolation, not a numerical zero. -/
theorem central_coefficients (z : ℝ) (h : Fin 4) :
    coefficientC z h 0 = 1 ∧ (coefficientD z h 0).re = 0 := by
  constructor
  · simp [coefficientC, cExpr]
  · simp [coefficientD, dCoefficientExpr, centralDExpr, CExpr.value, CExpr.real, Expr.value]

/-! ## Exact checks for the component enclosures -/

def componentExpr (h piece : Fin 4) : Fin 4 → Expr :=
  ![(cExpr h piece).re, (cExpr h piece).im,
    (dCoefficientExpr h piece).re, (dCoefficientExpr h piece).im]

def componentCenter (h piece : Fin 4) : Fin 4 → ℚ :=
  let c := residualCenter h piece
  ![c.reC, c.imC, c.reD, c.imD]

theorem coefficient_checks :
    ∀ h piece j : Fin 4,
      Expr.safe inputBoxes (componentExpr h piece j) = true ∧
      componentCenter h piece j - 1 / 100000000 ≤
        (Expr.bounds inputBoxes (componentExpr h piece j)).lower ∧
      (Expr.bounds inputBoxes (componentExpr h piece j)).upper ≤
        componentCenter h piece j + 1 / 100000000 := by
  intro h piece
  fin_cases h <;> fin_cases piece <;> decide +kernel

theorem component_error {z : ℝ} (hz : RootSpecification z)
    (h piece j : Fin 4) :
    |Expr.value (inputValues z) (componentExpr h piece j) -
      (componentCenter h piece j : ℝ)| ≤ (1 / 100000000 : ℝ) := by
  have hb := Expr.bounds_sound inputBoxes (inputValues z)
    (input_values_contained hz) (componentExpr h piece j)
    (coefficient_checks h piece j).1
  have hl : (componentCenter h piece j : ℝ) - 1 / 100000000 ≤
      (Expr.bounds inputBoxes (componentExpr h piece j)).lower := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (coefficient_checks h piece j).2.1
  have hu : ((Expr.bounds inputBoxes (componentExpr h piece j)).upper : ℝ) ≤
      (componentCenter h piece j : ℝ) + 1 / 100000000 := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (coefficient_checks h piece j).2.2
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

/-- Component bounds at an aspect root satisfying the isolating conditions. -/
theorem coefficient_errors {z : ℝ} (hz : RootSpecification z) (h piece : Fin 4) :
    |(coefficientC z h piece).re - ((residualCenter h piece).reC : ℝ)| ≤
        (1 / 100000000 : ℝ) ∧
    |(coefficientC z h piece).im - ((residualCenter h piece).imC : ℝ)| ≤
        (1 / 100000000 : ℝ) ∧
    |(coefficientD z h piece).re - ((residualCenter h piece).reD : ℝ)| ≤
        (1 / 100000000 : ℝ) ∧
    |(coefficientD z h piece).im - ((residualCenter h piece).imD : ℝ)| ≤
        (1 / 100000000 : ℝ) := by
  exact ⟨component_error hz h piece 0, component_error hz h piece 1,
    component_error hz h piece 2, component_error hz h piece 3⟩

/-- The true trigonometric residual satisfies the target norm estimate with
no component-enclosure assumptions left over. -/
theorem actual_residual_norm_le {z : ℝ} (hz : RootSpecification z)
    (h piece : Fin 4) (u : ℝ) (hu : u ∈ Set.Icc 0 heptagonL)
    (htan : Real.tan u ∈ Set.Icc (residualIntervalLower piece : ℝ)
      (residualIntervalUpper piece : ℝ)) :
    ‖ResidualTrig.residual (residualHarmonic h)
      (coefficientC z h piece).re (coefficientC z h piece).im
      (coefficientD z h piece).re (coefficientD z h piece).im u‖ ≤
      (residualAmplitude h : ℝ) * Real.sin (7 * u) := by
  obtain ⟨hcr, hci, hdr, hdi⟩ := coefficient_errors hz h piece
  apply ResidualTrig.residual_norm_le_on_half_cell h piece
    (coefficientC z h piece).re (coefficientC z h piece).im
    (coefficientD z h piece).re (coefficientD z h piece).im u hu
    ?_ hcr hci hdr hdi htan
  intro hp
  subst piece
  have hc := (central_coefficients z h).1
  exact ⟨by simpa using congrArg Complex.re hc,
    by simpa using congrArg Complex.im hc, (central_coefficients z h).2⟩

/-! ## The exact natural-piece selector and the complete Bloch cell -/

def tangentKnotExpr (j : Fin 3) : Expr :=
  (angleUnitExpr j).im / (angleUnitExpr j).re

def tangentKnot (z : ℝ) (j : Fin 3) : ℝ :=
  Expr.value (inputValues z) (tangentKnotExpr j)

def tangentLExpr : Expr := Expr.var 1 / Expr.var 2

/-- Each true knot lies in the overlap of its two adjacent rational intervals. -/
theorem knot_checks :
    (∀ j : Fin 3,
      Expr.safe inputBoxes (tangentKnotExpr j) = true ∧
      residualIntervalLower j.succ ≤
        (Expr.bounds inputBoxes (tangentKnotExpr j)).lower ∧
      (Expr.bounds inputBoxes (tangentKnotExpr j)).upper ≤
        residualIntervalUpper j.castSucc) ∧
    Expr.safe inputBoxes tangentLExpr = true ∧
    (Expr.bounds inputBoxes tangentLExpr).upper ≤ residualIntervalUpper 3 := by
  decide +kernel

theorem tangentKnot_enclosed {z : ℝ} (hz : RootSpecification z) (j : Fin 3) :
    (residualIntervalLower j.succ : ℝ) ≤ tangentKnot z j ∧
      tangentKnot z j ≤ (residualIntervalUpper j.castSucc : ℝ) := by
  have hb := Expr.bounds_sound inputBoxes (inputValues z)
    (input_values_contained hz) (tangentKnotExpr j) (knot_checks.1 j).1
  have hl : (residualIntervalLower j.succ : ℝ) ≤
      (Expr.bounds inputBoxes (tangentKnotExpr j)).lower := by
    exact_mod_cast (knot_checks.1 j).2.1
  have hu : ((Expr.bounds inputBoxes (tangentKnotExpr j)).upper : ℝ) ≤
      residualIntervalUpper j.castSucc := by
    exact_mod_cast (knot_checks.1 j).2.2
  exact ⟨hl.trans hb.1, hb.2.trans hu⟩

theorem tangentL_enclosed {z : ℝ} (hz : RootSpecification z) :
    Real.tan heptagonL ≤ (residualIntervalUpper 3 : ℝ) := by
  have hb := Expr.bounds_sound inputBoxes (inputValues z)
    (input_values_contained hz) tangentLExpr knot_checks.2.1
  have hu : ((Expr.bounds inputBoxes tangentLExpr).upper : ℝ) ≤
      residualIntervalUpper 3 := by exact_mod_cast knot_checks.2.2
  have hv : Expr.value (inputValues z) tangentLExpr = Real.tan heptagonL := by
    simp [tangentLExpr, inputValues, Expr.value, Real.tan_eq_sin_div_cos,
      div_eq_mul_inv]
  rw [hv] at hb
  exact hb.2.trans hu

def naturalPiece (z x : ℝ) : Fin 4 :=
  if x ≤ tangentKnot z 0 then 0 else
  if x ≤ tangentKnot z 1 then 1 else
  if x ≤ tangentKnot z 2 then 2 else 3

/-- The closed interval endpoints are covered without a mesh or a rounded
replacement for any of the three exact knot positions. -/
theorem naturalPiece_interval {z : ℝ} (hz : RootSpecification z)
    (x : ℝ) (hx0 : 0 ≤ x) (hxu : x ≤ Real.tan heptagonL) :
    x ∈ Set.Icc (residualIntervalLower (naturalPiece z x) : ℝ)
      (residualIntervalUpper (naturalPiece z x) : ℝ) := by
  have h₀ := tangentKnot_enclosed hz 0
  have h₁ := tangentKnot_enclosed hz 1
  have h₂ := tangentKnot_enclosed hz 2
  have hL := tangentL_enclosed hz
  unfold naturalPiece
  split_ifs with ha hb hc
  · refine ⟨?_, ha.trans h₀.2⟩
    simpa [residualIntervalLower] using hx0
  · exact ⟨h₀.1.trans (le_of_not_ge ha), hb.trans h₁.2⟩
  · exact ⟨h₁.1.trans (le_of_not_ge hb), hc.trans h₂.2⟩
  · exact ⟨h₂.1.trans (le_of_not_ge hc), hxu.trans hL⟩

def positiveResidual (z : ℝ) (h : Fin 4) (u : ℝ) : ℂ :=
  let piece := naturalPiece z (Real.tan u)
  ResidualTrig.residual (residualHarmonic h)
    (coefficientC z h piece).re (coefficientC z h piece).im
    (coefficientD z h piece).re (coefficientD z h piece).im u

theorem positiveResidual_norm_le {z : ℝ} (hz : RootSpecification z)
    (h : Fin 4) (u : ℝ) (hu : u ∈ Set.Icc 0 heptagonL) :
    ‖positiveResidual z h u‖ ≤
      (residualAmplitude h : ℝ) * Real.sin (7 * u) := by
  have hL : heptagonL < Real.pi / 2 := by
    unfold heptagonL
    linarith [Real.pi_pos]
  have huI : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hu.1, Real.pi_pos], hu.2.trans_lt hL⟩
  have hLI : heptagonL ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [heptagonL_pos, Real.pi_pos], hL⟩
  have ht0 : 0 ≤ Real.tan u :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hu.1 (hu.2.trans hL.le)
  have htu : Real.tan u ≤ Real.tan heptagonL :=
    Real.strictMonoOn_tan.monotoneOn huI hLI hu.2
  exact actual_residual_norm_le hz h (naturalPiece z (Real.tan u)) u hu
    (naturalPiece_interval hz (Real.tan u) ht0 htu)

/-- The reflection law extends the explicitly defined positive-cell residual. -/
def cellResidual (z : ℝ) (h : Fin 4) (u : ℝ) : ℂ :=
  if 0 ≤ u then positiveResidual z h u else star (positiveResidual z h (-u))

/-- A concrete whole-cell estimate for all four actual interpolation
coefficient families. Only the aspect root and the cell interval occur as
hypotheses; the component enclosures and interval selection are proved above. -/
theorem true_residual_cell_bound {z : ℝ} (hz : RootSpecification z)
    (h : Fin 4) (u : ℝ) (hu : |u| ≤ heptagonL) :
    ‖cellResidual z h u‖ ≤
      (residualAmplitude h : ℝ) * Real.sin (7 * |u|) := by
  by_cases hs : 0 ≤ u
  · have hcell : u ∈ Set.Icc 0 heptagonL :=
      ⟨hs, by simpa only [abs_of_nonneg hs] using hu⟩
    simpa [cellResidual, hs, abs_of_nonneg hs] using
      positiveResidual_norm_le hz h u hcell
  · have hneg : u < 0 := lt_of_not_ge hs
    have hcell : -u ∈ Set.Icc 0 heptagonL :=
      ⟨by linarith, by simpa only [abs_of_neg hneg] using hu⟩
    simpa [cellResidual, hs, abs_of_neg hneg] using
      positiveResidual_norm_le hz h (-u) hcell

end Linderholm.ResidualCoefficients
