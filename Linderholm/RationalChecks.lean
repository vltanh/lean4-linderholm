module

public import Linderholm.PolynomialPositivity

@[expose] public section

/-!
# Exact rational arithmetic for the hand proof

Uncompiled draft; no Lean executable has been run.

The finite statements here recompute the twelve near-range rational
substitutions and all 232 normalized Bernstein coefficients from the printed
centers. Their proof terms use ordinary kernel decision or exact algebra, never
an external certificate file or a native evaluator.

These declarations do NOT establish the enclosure of the transcendental
constants or the true C,D coefficients. The middle-range table is explicitly
only a table of proposed upper bounds until its analytic enclosure bridge is
proved. That distinction is part of the formalization boundary.
-/

namespace Linderholm.Certificate

open scoped BigOperators

/-! ## The twelve actual near-range substitutions -/

def nearPiLower : ℚ := 31415926 / 10000000
def nearPiUpper : ℚ := 31415927 / 10000000
def nearMUpper : ℚ := 3183099 / 5000000
def nearAreaUpper : ℚ := 3859721 / 5000000
def nearHLower : ℚ := 1499541 / 1250000
def nearKappaUpper : ℚ := 81 * nearPiUpper / 14000

def nearCutoff : Fin 4 → ℕ := ![37, 37, 21, 21]
def nearEpsilon : Fin 4 → ℚ := ![1 / 160, 1 / 20, 1 / 20, 3 / 40]
def nearSlope : Fin 3 → ℚ := ![0, 23 / 6725, 19 / 4340]

def nearGapNumerator : Fin 4 → Fin 3 → ℤ :=
  ![![-58853, -82401, -89490],
    ![-102927, -69462, -91751],
    ![-255016, -267599, -299055],
    ![-242826, -106081, -130631]]

def nearGapUpper (row : Fin 4) (column : Fin 3) : ℚ :=
  (nearGapNumerator row column : ℚ) / 1000000000

/-- The only arguments used below are the odd integers from 3 through 35.
The zero default makes no assertion about an unretained harmonic. -/
def nearAmplitude (n : ℕ) (ε t : ℚ) : ℚ :=
  let b3 := ε / 20 + 13 * ε * t
  let b5 := 3 * ε / 25 + 31 * ε * t
  match n with
  | 3 => b3
  | 5 => b5
  | 7 => nearMUpper - ε
  | 9 => min (b5 + 2 * ε) (6 * ε / 5 + 300 * ε * t)
  | 11 => min (b3 + 2 * ε) (11 * ε / 10 + 230 * ε * t)
  | 13 => 2 * ε
  | 15 => 2 * ε
  | 17 => b3 + 2 * ε
  | 19 => b5 + 2 * ε
  | 21 => nearMUpper / 3 + ε
  | 23 => b5 + 4 * ε
  | 25 => b3 + 4 * ε
  | 27 => 4 * ε
  | 29 => 4 * ε
  | 31 => b3 + 4 * ε
  | 33 => b5 + 4 * ε
  | 35 => nearMUpper / 5 + 3 * ε
  | _ => 0

/-- Equations (7)--(8) of the hand-proof companion after the stated outward
rational substitutions. Every operation in this definition is rational. -/
def nearRationalUpper (N : ℕ) (ε t : ℚ) : ℚ :=
  nearPiUpper / (4 * ((N : ℚ) ^ 2 - 1)) +
    (nearPiUpper / 2) *
      (∑ j ∈ Finset.range ((N - 3) / 2),
        (1 / ((2 * (j : ℚ) + 3) ^ 2 - 1) -
          1 / ((N : ℚ) ^ 2 - 1)) *
          nearAmplitude (2 * j + 3) ε t ^ 2) -
    nearPiLower / 4 + nearAreaUpper +
    (2 * nearAreaUpper / nearHLower) * ε * (nearKappaUpper - t) +
    (nearAreaUpper / nearHLower ^ 2) * ε ^ 2 * (nearKappaUpper - t) ^ 2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem near_rational_substitutions :
    ∀ row : Fin 4, ∀ column : Fin 3,
      nearRationalUpper (nearCutoff row) (nearEpsilon row) (nearSlope column) <
        nearGapUpper row column := by
  decide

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

structure ResidualCenter where
  reC : ℚ
  imC : ℚ
  reD : ℚ
  imD : ℚ
  deriving DecidableEq

def residualHarmonic : Fin 4 → ℕ := ![3, 5, 9, 11]
def residualAmplitude : Fin 4 → ℚ := ![1 / 20, 3 / 25, 6 / 5, 11 / 10]

/-- Decimal centers from the manuscript, represented as exact rationals. -/
def residualCenter : Fin 4 → Fin 4 → ResidualCenter :=
  ![![⟨1, 0, 0, -316884452 / 100000000⟩,
      ⟨105178119 / 100000000, -7723765 / 100000000,
        -79645739 / 100000000, -198083600 / 100000000⟩,
      ⟨106732260 / 100000000, 3163279 / 100000000,
        -94665097 / 100000000, -303297012 / 100000000⟩,
      ⟨116697447 / 100000000, -2694318 / 100000000,
        -176421399 / 100000000, -255240172 / 100000000⟩],
    ![⟨1, 0, 0, -492072228 / 100000000⟩,
      ⟨120062361 / 100000000, 9507992 / 100000000,
        -308583395 / 100000000, -638316657 / 100000000⟩,
      ⟨114379322 / 100000000, -16126215 / 100000000,
        -253661965 / 100000000, -390585270 / 100000000⟩,
      ⟨131451639 / 100000000, -37810013 / 100000000,
        -393726514 / 100000000, -212687258 / 100000000⟩],
    ![⟨1, 0, 0, -1552843993 / 100000000⟩,
      ⟨152938290 / 100000000, -203168345 / 100000000,
        -814254954 / 100000000, 1572131008 / 100000000⟩,
      ⟨-67384498 / 100000000, -88663144 / 100000000,
        1314965125 / 100000000, 465542008 / 100000000⟩,
      ⟨193480926 / 100000000, -80705197 / 100000000,
        -825224611 / 100000000, 400253493 / 100000000⟩],
    ![⟨1, 0, 0, -1600768964 / 100000000⟩,
      ⟨115985462 / 100000000, -158044673 / 100000000,
        -245875755 / 100000000, 830149364 / 100000000⟩,
      ⟨214116992 / 100000000, 2155201 / 100000000,
        -1194228061 / 100000000, -718037248 / 100000000⟩,
      ⟨146778679 / 100000000, -183472650 / 100000000,
        -641771686 / 100000000, 804889076 / 100000000⟩]]

def residualIntervalLower : Fin 4 → ℚ :=
  ![0, 65014390482 / 1000000000000,
    103475816903 / 1000000000000, 121888923890 / 1000000000000]

def residualIntervalUpper : Fin 4 → ℚ :=
  ![65014390483 / 1000000000000, 103475816904 / 1000000000000,
    121888923891 / 1000000000000, 228243474391 / 1000000000000]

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

/-- Real and imaginary coefficients of (1+iX)^n. -/
def realBinomialCoefficient (n k : ℕ) : ℚ :=
  if k % 2 = 0 then (Nat.choose n k : ℚ) * (-1) ^ (k / 2) else 0

def imagBinomialCoefficient (n k : ℕ) : ℚ :=
  if k % 2 = 1 then (Nat.choose n k : ℚ) * (-1) ^ ((k - 1) / 2) else 0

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
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem central_constant_and_linear_zero :
    ∀ h : Fin 4, rawResidualCoefficient h 0 0 = 0 ∧
      rawResidualCoefficient h 0 1 = 0 := by
  decide

/-- Exactly 4×(13+15+15+15)=232 coefficient inequalities. All coefficients
are recomputed from the printed centers and interval endpoints above. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem residual_center_coefficients :
    ∀ h piece : Fin 4, ∀ k : Fin 15,
      k.val ≤ residualDegree piece →
        residualCoefficientLower h piece < residualCenterBernstein h piece k.val := by
  decide

theorem residual_coefficient_margin :
    ∀ h piece : Fin 4,
      (7 / 5000000 : ℚ) < residualCoefficientLower h piece := by
  decide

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

noncomputable def realBinomialValue (n : ℕ) (x : ℝ) : ℝ :=
  powerSum n (fun k => (realBinomialCoefficient n k : ℝ)) x

noncomputable def imagBinomialValue (n : ℕ) (x : ℝ) : ℝ :=
  powerSum n (fun k => (imagBinomialCoefficient n k : ℝ)) x

/-- The real form of equation (23). The complex product has been expanded
as Re((C+DX)(U+iV))=(Re C+Re D X)U-(Im C+Im D X)V. -/
noncomputable def rawResidualExpression (h piece : Fin 4) (x : ℝ) : ℝ :=
  let c := residualCenter h piece
  let n := residualHarmonic h
  let a : ℝ := residualAmplitude h
  a ^ 2 * imagBinomialValue 7 x ^ 2 -
    (1 + x ^ 2) ^ 7 -
    (((c.reC : ℝ) ^ 2 + (c.imC : ℝ) ^ 2) +
      2 * ((c.reC : ℝ) * c.reD + (c.imC : ℝ) * c.imD) * x +
      ((c.reD : ℝ) ^ 2 + (c.imD : ℝ) ^ 2) * x ^ 2) *
      (1 + x ^ 2) ^ 6 +
    2 * (((c.reC : ℝ) + (c.reD : ℝ) * x) *
        realBinomialValue n x -
      ((c.imC : ℝ) + (c.imD : ℝ) * x) * imagBinomialValue n x) *
      (1 + x ^ 2) ^ ((13 - n) / 2)

/-- A finite polynomial identity, proved by expansion and ring normalization.
This is not the later trigonometric identity involving the true coefficients. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem rawResidualPolynomial_eq_expression (h piece : Fin 4) (x : ℝ) :
    rawResidualPolynomial h piece x = rawResidualExpression h piece x := by
  fin_cases h <;> fin_cases piece <;>
    norm_num [rawResidualPolynomial, rawResidualExpression, realBinomialValue,
      imagBinomialValue, powerSum, rawResidualCoefficient, residualCenter,
      residualHarmonic, residualAmplitude, coefficientConvolution,
      realBinomialCoefficient, imagBinomialCoefficient, evenPowerCoefficient,
      shiftedCoefficient, Finset.sum_range_succ, Nat.choose] <;> ring

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem rawResidualPolynomial_factor (h piece : Fin 4) (x : ℝ) :
    rawResidualPolynomial h piece x =
      (if piece = 0 then x ^ 2 else 1) * reducedResidualPolynomial h piece x := by
  fin_cases h <;> fin_cases piece <;>
    norm_num [rawResidualPolynomial, reducedResidualPolynomial, powerSum,
      residualDegree, reducedResidualCoefficient, rawResidualCoefficient,
      residualCenter, residualHarmonic, residualAmplitude, coefficientConvolution,
      realBinomialCoefficient, imagBinomialCoefficient, evenPowerCoefficient,
      shiftedCoefficient, Finset.sum_range_succ, Nat.choose] <;> ring

/-- The exact finite Bernstein representation. There are sixteen identities,
with no sampled evaluations of x. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem residual_bernstein_identity (h piece : Fin 4) (x : ℝ) :
    ((residualIntervalUpper piece : ℝ) - residualIntervalLower piece) ^
        residualDegree piece * reducedResidualPolynomial h piece x =
      bernsteinExpansion (residualDegree piece)
        (residualIntervalLower piece) (residualIntervalUpper piece)
        (fun k => (residualCenterBernstein h piece k : ℝ)) x := by
  fin_cases h <;> fin_cases piece <;>
    norm_num [reducedResidualPolynomial, powerSum, residualDegree,
      residualIntervalLower, residualIntervalUpper, residualCenterBernstein,
      normalizedBernsteinCoefficient, bernsteinExpansion, bernsteinWeight,
      reducedResidualCoefficient, rawResidualCoefficient, residualCenter,
      residualHarmonic, residualAmplitude, coefficientConvolution,
      realBinomialCoefficient, imagBinomialCoefficient, evenPowerCoefficient,
      shiftedCoefficient, Finset.sum_range_succ, Nat.choose] <;> ring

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
      (residualCoefficientLower h piece : ℝ) := by exact_mod_cast hlQ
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
