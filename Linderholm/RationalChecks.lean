module

public import Linderholm.PolynomialPositivity

@[expose] public section

/-!
# Exact rational arithmetic for the hand proof

The rational substitutions for the near-range exclusion and the Bernstein
coefficients of the residual polynomials are computed from their defining
formulas. The interval analysis for transcendental quantities uses the
resulting rational bounds.
-/

namespace Linderholm.Certificate

open scoped BigOperators

/-! ## The twelve actual near-range substitutions -/

def nearGapNumerator : Fin 4 → Fin 3 → ℤ :=
  ![![-58853, -82401, -89490],
    ![-102927, -69462, -91751],
    ![-255016, -267599, -299055],
    ![-242826, -106081, -130631]]

def nearGapUpper (row : Fin 4) (column : Fin 3) : ℚ :=
  (nearGapNumerator row column : ℚ) / 1000000000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem near_rational_substitutions :
    ∀ row : Fin 4, ∀ column : Fin 3,
      nearRationalUpper (nearCutoff row) (nearEpsilon row) (nearSlope column) <
        nearGapUpper row column := by
  decide +kernel

theorem near_gap_table_negative (row : Fin 4) (column : Fin 3) :
    nearGapUpper row column < 0 := by
  fin_cases row <;> fin_cases column <;>
    norm_num [nearGapUpper, nearGapNumerator]

theorem near_rational_exclusions (row : Fin 4) (column : Fin 3) :
    nearRationalUpper (nearCutoff row) (nearEpsilon row) (nearSlope column) < 0 :=
  lt_trans (near_rational_substitutions row column)
    (near_gap_table_negative row column)

theorem near_derivative_rational_bounds :
    (159512057314687345777838867 : ℚ) /
        143256960000000000000000000 < 28 / 25 ∧
      (9669278151189722746207 : ℚ) /
        8448000000000000000000 < 23 / 20 := by
  norm_num

/-! ## The middle table: a sign check with its exact scope exposed -/

/-- These are the manuscript's ten upper bounds. Proving that each number
bounds the actual irrational vertex value is a distinct analytic obligation. -/
def middleGapNumerator : Fin 10 → ℤ :=
  ![-779535, -3025009, -600865, -1351104, -499792,
    -6934506, -7162019, -20501284, -28516263, -38533167]

def middleGapUpper (i : Fin 10) : ℚ :=
  (middleGapNumerator i : ℚ) / 10000000000

theorem middle_gap_table_margin (i : Fin 10) :
    middleGapUpper i < -(1 / 25000 : ℚ) := by
  fin_cases i <;> norm_num [middleGapUpper, middleGapNumerator]

/-! ## The sixteen rational-center polynomials -/

/-- Dividing the central polynomial by X² reduces its degree from 14 to 12. -/
def residualDegree (piece : Fin 4) : ℕ := if piece = 0 then 12 else 14

def residualCoefficientLower : Fin 4 → Fin 4 → ℚ :=
  ![![132 / 10000, 55 / 1000000, 422 / 1000000, 414 / 1000000],
    ![640 / 10000, 269 / 1000000, 1533 / 1000000, 4584 / 1000000],
    ![10449 / 1000, 4416 / 100000, 30300 / 100000, 27060 / 100000],
    ![6668 / 1000, 2818 / 100000, 28483 / 100000, 28232 / 100000]]

/-- Coefficient of X^k in (1+X²)^m. -/
def evenPowerCoefficient (m k : ℕ) : ℚ :=
  if k % 2 = 0 then (Nat.choose m (k / 2) : ℚ) else 0

def shiftedCoefficient (p : ℕ → ℚ) (shift k : ℕ) : ℚ :=
  if shift ≤ k then p (k - shift) else 0

def coefficientConvolution (p q : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k + 1), p i * q (k - i)

/-- Coefficient form of equation (23), with exact rational C,D centers. -/
def rawResidualCoefficient (h piece : Fin 4) (k : ℕ) : ℚ :=
  let c := residualCenter h piece
  let n := residualHarmonic h
  let a := residualAmplitude h
  let normC := c.reC ^ 2 + c.imC ^ 2
  let normD := c.reD ^ 2 + c.imD ^ 2
  let cross := 2 * (c.reC * c.reD + c.imC * c.imD)
  let mixed := fun i =>
    c.reC * realBinomialCoefficient n i -
      c.imC * imagBinomialCoefficient n i +
      c.reD * shiftedCoefficient (realBinomialCoefficient n) 1 i -
      c.imD * shiftedCoefficient (imagBinomialCoefficient n) 1 i
  a ^ 2 *
      coefficientConvolution (imagBinomialCoefficient 7)
        (imagBinomialCoefficient 7) k -
    evenPowerCoefficient 7 k -
    normC * evenPowerCoefficient 6 k -
    cross * shiftedCoefficient (evenPowerCoefficient 6) 1 k -
    normD * shiftedCoefficient (evenPowerCoefficient 6) 2 k +
    2 * coefficientConvolution mixed
      (evenPowerCoefficient ((13 - n) / 2)) k

def reducedResidualCoefficient (h piece : Fin 4) (k : ℕ) : ℚ :=
  rawResidualCoefficient h piece (if piece = 0 then k + 2 else k)

/-- The finite sum (24). Terms with i<j vanish because choose i j = 0. -/
def normalizedBernsteinCoefficient (d : ℕ) (A B : ℚ)
    (p : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1),
    ((Nat.choose k j : ℚ) / (Nat.choose d j : ℚ)) * (B - A) ^ j *
      (∑ i ∈ Finset.range (d + 1),
        p i * (Nat.choose i j : ℚ) * A ^ (i - j))

def residualCenterBernstein (h piece : Fin 4) (k : ℕ) : ℚ :=
  normalizedBernsteinCoefficient (residualDegree piece)
    (residualIntervalLower piece) (residualIntervalUpper piece)
    (reducedResidualCoefficient h piece) k

theorem residual_degree_le (piece : Fin 4) : residualDegree piece ≤ 14 := by
  fin_cases piece <;> norm_num [residualDegree]

theorem residual_intervals_ordered (piece : Fin 4) :
    0 ≤ residualIntervalLower piece ∧
      residualIntervalLower piece < residualIntervalUpper piece ∧
      residualIntervalUpper piece < 229 / 1000 := by
  fin_cases piece <;>
    norm_num [residualIntervalLower, residualIntervalUpper]

theorem residual_intervals_overlap :
    ∀ i : Fin 3, residualIntervalLower i.succ ≤ residualIntervalUpper i.castSucc := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem central_constant_and_linear_zero :
    ∀ h : Fin 4, rawResidualCoefficient h 0 0 = 0 ∧
      rawResidualCoefficient h 0 1 = 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
/-- Each normalized Bernstein coefficient exceeds the tabulated margin. -/
theorem residual_center_coefficients :
    ∀ h piece : Fin 4, ∀ k : Fin 15,
      k.val ≤ residualDegree piece →
        residualCoefficientLower h piece < residualCenterBernstein h piece k.val := by
  decide +kernel

theorem residual_coefficient_margin :
    ∀ h piece : Fin 4,
      (7 / 5000000 : ℚ) < residualCoefficientLower h piece := by
  decide +kernel

/-! ## Elementary rational estimates for perturbation and spread -/

theorem perturbation_rational_bounds :
    (1229 / 1000 : ℚ) ^ 11 < 10 ∧
    (1052441 / 1000000 : ℚ) ^ 6 < 7 / 5 ∧
    (533 / 500 : ℚ) ^ 10 < 2 ∧
    (251089 / 250000 : ℚ) ^ 6 < 103 / 100 := by
  norm_num

/-- Uniform noncentral error bound after replacing b by 229/1000,
F by 10 and each remaining power factor by the printed rational bounds. -/
theorem noncentral_perturbation_budget :
    let e : ℚ := 2 * (1 / 100000000) * (1 + 229 / 1000)
    (2 * 10 * e + e ^ 2) * (7 / 5) +
      2 * e * 10 * (7 / 5) < 7 / 5000000 := by
  norm_num

theorem central_perturbation_budget :
    ((2 * 17 * (1 / 100000000 : ℚ) + (1 / 100000000 : ℚ) ^ 2) *
      (103 / 100) +
      2 * (1 / 100000000 : ℚ) * 11 * 2 * (103 / 100)) < 1 / 1000000 := by
  norm_num

theorem spread_norm_lower_squares :
    (256 / 1000 : ℚ) ^ 2 < (238 / 1000 : ℚ) ^ 2 + (96 / 1000 : ℚ) ^ 2 ∧
      (8 / 100 : ℚ) ^ 2 <
        (449 / 100000 : ℚ) ^ 2 + (7991 / 100000 : ℚ) ^ 2 := by
  norm_num

theorem spread_multiplier_squares :
    16 * ((1 / 4 : ℚ) + (65 / 100 : ℚ) ^ 2) <
        13 ^ 2 * (256 / 1000 : ℚ) ^ 2 ∧
    16 * ((1 / 4 : ℚ) + (35 / 100 : ℚ) ^ 2) <
        31 ^ 2 * (8 / 100 : ℚ) ^ 2 ∧
    16 * ((1 / 4 : ℚ) + (575 / 100 : ℚ) ^ 2) <
        300 ^ 2 * (8 / 100 : ℚ) ^ 2 ∧
    16 * ((1 / 4 : ℚ) + (14 : ℚ) ^ 2) <
        230 ^ 2 * (256 / 1000 : ℚ) ^ 2 := by
  norm_num

/-! ## Real polynomials and the representation identities -/

noncomputable def rawResidualPolynomial (h piece : Fin 4) (x : ℝ) : ℝ :=
  powerSum 14 (fun k => (rawResidualCoefficient h piece k : ℝ)) x

noncomputable def reducedResidualPolynomial (h piece : Fin 4) (x : ℝ) : ℝ :=
  powerSum (residualDegree piece)
    (fun k => (reducedResidualCoefficient h piece k : ℝ)) x

open Lean Meta Simp in
/-- Reduce closed rational coefficients before normalizing the real polynomial. -/
private meta def reduceRationalProjection (e : Expr) : SimpM DStep := do
  if e.hasFVar || e.hasLooseBVars || e.hasMVar then return .continue
  let value ← withTransparency .all (Lean.Meta.reduce e)
  return if e == value then .continue else .done value

dsimproc_decl reduceRatNumerator (Rat.num _) := reduceRationalProjection
dsimproc_decl reduceRatDenominator (Rat.den _) := reduceRationalProjection

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
/-- The rational coefficients expand to the real residual expression. -/
theorem rawResidualPolynomial_eq_expression (h piece : Fin 4) (x : ℝ) :
    rawResidualPolynomial h piece x = rawResidualExpression h piece x := by
  fin_cases h <;> fin_cases piece <;>
    norm_num [rawResidualPolynomial, rawResidualExpression, realBinomialValue,
      imagBinomialValue, powerSum, residualCenter,
      residualHarmonic, residualAmplitude, Rat.cast_def,
      reduceRatNumerator, reduceRatDenominator, Finset.sum_range_succ, Nat.choose] <;> ring

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem rawResidualPolynomial_factor (h piece : Fin 4) (x : ℝ) :
    rawResidualPolynomial h piece x =
      (if piece = 0 then x ^ 2 else 1) * reducedResidualPolynomial h piece x := by
  fin_cases h <;> fin_cases piece <;>
    norm_num [rawResidualPolynomial, reducedResidualPolynomial, powerSum,
      residualDegree, reducedResidualCoefficient,
      residualCenter, residualHarmonic, residualAmplitude, Rat.cast_def,
      reduceRatNumerator, reduceRatDenominator, Finset.sum_range_succ, Nat.choose] <;> ring

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
/-- The Bernstein expansion equals the power expansion times the interval scale. -/
theorem residual_bernstein_identity (h piece : Fin 4) (x : ℝ) :
    ((residualIntervalUpper piece : ℝ) - residualIntervalLower piece) ^
        residualDegree piece * reducedResidualPolynomial h piece x =
      bernsteinExpansion (residualDegree piece)
        (residualIntervalLower piece) (residualIntervalUpper piece)
        (fun k => (residualCenterBernstein h piece k : ℝ)) x := by
  fin_cases h <;> fin_cases piece <;>
    norm_num [reducedResidualPolynomial, powerSum, residualDegree,
      residualIntervalLower, residualIntervalUpper, bernsteinExpansion, bernsteinWeight,
      reducedResidualCoefficient, residualCenter,
      residualHarmonic, residualAmplitude, Rat.cast_def,
      reduceRatNumerator, reduceRatDenominator, Finset.sum_range_succ, Nat.choose] <;> ring

theorem residual_center_coefficient_positive (h piece : Fin 4) (k : ℕ)
    (hk : k ≤ residualDegree piece) :
    0 < (residualCenterBernstein h piece k : ℝ) := by
  have hk15 : k < 15 := by
    have hd := residual_degree_le piece
    omega
  have hl := residual_coefficient_margin h piece
  have hb := residual_center_coefficients h piece ⟨k, hk15⟩ hk
  have hpos : (0 : ℚ) < residualCenterBernstein h piece k := by linarith
  exact_mod_cast hpos

/-- Positivity of the entire rational-center polynomial on its interval,
obtained from the finite coefficient proof and exact representation. -/
theorem reducedResidualPolynomial_pos (h piece : Fin 4) (x : ℝ)
    (hx : x ∈ Set.Icc (residualIntervalLower piece : ℝ)
      (residualIntervalUpper piece : ℝ)) :
    0 < reducedResidualPolynomial h piece x := by
  have habQ := (residual_intervals_ordered piece).2.1
  have hab : (residualIntervalLower piece : ℝ) <
      (residualIntervalUpper piece : ℝ) := by exact_mod_cast habQ
  exact positive_of_bernstein_representation
    (residualDegree piece) (residualIntervalLower piece)
    (residualIntervalUpper piece)
    (fun k => (residualCenterBernstein h piece k : ℝ))
    (reducedResidualPolynomial h piece) x hab
    (residual_center_coefficient_positive h piece) hx
    (residual_bernstein_identity h piece x)

theorem rawResidualPolynomial_nonneg (h piece : Fin 4) (x : ℝ)
    (hx : x ∈ Set.Icc (residualIntervalLower piece : ℝ)
      (residualIntervalUpper piece : ℝ)) :
    0 ≤ rawResidualPolynomial h piece x := by
  rw [rawResidualPolynomial_factor]
  have hp := (reducedResidualPolynomial_pos h piece x hx).le
  split_ifs
  · exact mul_nonneg (sq_nonneg x) hp
  · simpa using hp

theorem rawResidualExpression_nonneg (h piece : Fin 4) (x : ℝ)
    (hx : x ∈ Set.Icc (residualIntervalLower piece : ℝ)
      (residualIntervalUpper piece : ℝ)) :
    0 ≤ rawResidualExpression h piece x := by
  rw [← rawResidualPolynomial_eq_expression]
  exact rawResidualPolynomial_nonneg h piece x hx

/-- Transfer to a true coefficient is conditional on a proved error enclosure.
It does not silently assert that the manuscript's transcendental coefficients
have already been enclosed in Lean. -/
theorem true_bernstein_coefficient_positive (h piece : Fin 4) (k : ℕ)
    (actual : ℝ) (hk : k ≤ residualDegree piece)
    (hclose : |actual - (residualCenterBernstein h piece k : ℝ)| ≤
      (7 / 5000000 : ℝ)) :
    0 < actual := by
  have hk15 : k < 15 := by
    have hd := residual_degree_le piece
    omega
  have hbQ := residual_center_coefficients h piece ⟨k, hk15⟩ hk
  have hlQ := residual_coefficient_margin h piece
  have hb : (residualCoefficientLower h piece : ℝ) <
      (residualCenterBernstein h piece k : ℝ) := by exact_mod_cast hbQ
  have hl : (7 / 5000000 : ℝ) <
      (residualCoefficientLower h piece : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr hlQ
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact h
  exact coefficient_positive_of_abs_error actual
    (residualCenterBernstein h piece k) (7 / 5000000)
    (residualCoefficientLower h piece) hl hb.le hclose

/-- A real polynomial with the certified perturbation of all its Bernstein
coefficients is positive throughout the natural interval. Both the exact
representation and the actual-coefficient enclosure remain explicit. -/
theorem true_residual_polynomial_positive (h piece : Fin 4)
    (P : ℝ → ℝ) (actual : ℕ → ℝ) (x : ℝ)
    (hclose : ∀ k ≤ residualDegree piece,
      |actual k - (residualCenterBernstein h piece k : ℝ)| ≤
        (7 / 5000000 : ℝ))
    (hrep : ((residualIntervalUpper piece : ℝ) -
        residualIntervalLower piece) ^ residualDegree piece * P x =
      bernsteinExpansion (residualDegree piece)
        (residualIntervalLower piece) (residualIntervalUpper piece) actual x)
    (hx : x ∈ Set.Icc (residualIntervalLower piece : ℝ)
      (residualIntervalUpper piece : ℝ)) :
    0 < P x := by
  have habQ := (residual_intervals_ordered piece).2.1
  have hab : (residualIntervalLower piece : ℝ) <
      (residualIntervalUpper piece : ℝ) := by exact_mod_cast habQ
  apply positive_of_bernstein_representation (residualDegree piece)
    (residualIntervalLower piece) (residualIntervalUpper piece)
    actual P x hab
  · intro k hk
    exact true_bernstein_coefficient_positive h piece k (actual k) hk (hclose k hk)
  · exact hx
  · exact hrep

end Linderholm.Certificate
