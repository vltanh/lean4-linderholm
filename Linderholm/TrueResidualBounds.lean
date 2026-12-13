module

public import Linderholm.MiddleCertificates

@[expose] public section

/-!
# True residual polynomials on the complete component boxes

The rational interval evaluator bounds the Bernstein coefficients of the
residual polynomial throughout the component enclosures for C and D.
The resulting positivity holds uniformly over those enclosures.
-/

namespace Linderholm.TrueResidual

open Linderholm.Certificate Linderholm.IntervalCertificate
open scoped BigOperators

/-- Eight scalar coefficients multiplying
1, Re C, Im C, Re D, Im D, |C|², Re(C conj D), |D|². -/
def rawBasis (h : Fin 4) (k : ℕ) : Fin 8 → ℚ :=
  let n := residualHarmonic h
  let a := residualAmplitude h
  let E := evenPowerCoefficient ((13 - n) / 2)
  let U := realBinomialCoefficient n
  let V := imagBinomialCoefficient n
  ![a ^ 2 * coefficientConvolution (imagBinomialCoefficient 7)
        (imagBinomialCoefficient 7) k - evenPowerCoefficient 7 k,
    2 * coefficientConvolution U E k,
    -2 * coefficientConvolution V E k,
    2 * coefficientConvolution (shiftedCoefficient U 1) E k,
    -2 * coefficientConvolution (shiftedCoefficient V 1) E k,
    -evenPowerCoefficient 6 k,
    -2 * shiftedCoefficient (evenPowerCoefficient 6) 1 k,
    -shiftedCoefficient (evenPowerCoefficient 6) 2 k]

def reducedBasis (h piece : Fin 4) (k : ℕ) : Fin 8 → ℚ :=
  rawBasis h (if piece = 0 then k + 2 else k)

def bernsteinBasis (h piece : Fin 4) (k : ℕ) : Fin 8 → ℚ :=
  fun r => normalizedBernsteinCoefficient (residualDegree piece)
    (residualIntervalLower piece) (residualIntervalUpper piece)
    (fun i => reducedBasis h piece i r) k

noncomputable def quadraticValue (b : Fin 8 → ℚ) (cr ci dr di : ℝ) : ℝ :=
  (b 0 : ℝ) + (b 1 : ℝ) * cr + (b 2 : ℝ) * ci +
    (b 3 : ℝ) * dr + (b 4 : ℝ) * di +
    (b 5 : ℝ) * (cr ^ 2 + ci ^ 2) +
    (b 6 : ℝ) * (cr * dr + ci * di) +
    (b 7 : ℝ) * (dr ^ 2 + di ^ 2)

def quadraticExpr (b : Fin 8 → ℚ) : Expr :=
  .const (b 0) + .const (b 1) * .var 0 + .const (b 2) * .var 1 +
    .const (b 3) * .var 2 + .const (b 4) * .var 3 +
    .const (b 5) * (Expr.square (.var 0) + Expr.square (.var 1)) +
    .const (b 6) * (.var 0 * .var 2 + .var 1 * .var 3) +
    .const (b 7) * (Expr.square (.var 2) + Expr.square (.var 3))

noncomputable def componentValues (cr ci dr di : ℝ) : Fin 7 → ℝ :=
  ![cr, ci, dr, di, 0, 0, 0]

theorem quadraticExpr_value (b : Fin 8 → ℚ) (cr ci dr di : ℝ) :
    Expr.value (componentValues cr ci dr di) (quadraticExpr b) =
      quadraticValue b cr ci dr di := by
  simp [quadraticExpr, quadraticValue, componentValues,
    Expr.value, Expr.square, pow_two]

theorem quadraticExpr_safe (boxes : Fin 7 → Interval) (b : Fin 8 → ℚ) :
    Expr.safe boxes (quadraticExpr b) = true := by
  rfl

def expandedComponent (q : ℚ) : Interval :=
  ⟨q - 1 / 100000000, q + 1 / 100000000⟩

/-- The central exact equalities are retained; all other displayed components
are allowed their full independent error intervals. -/
def componentBoxes (h piece : Fin 4) : Fin 7 → Interval :=
  let c := residualCenter h piece
  if piece = 0 then
    ![Interval.point 1, Interval.point 0, Interval.point 0,
      expandedComponent c.imD, Interval.point 0,
      Interval.point 0, Interval.point 0]
  else
    ![expandedComponent c.reC, expandedComponent c.imC,
      expandedComponent c.reD, expandedComponent c.imD,
      Interval.point 0, Interval.point 0, Interval.point 0]

theorem expandedComponent_contains (q : ℚ) (x : ℝ)
    (hx : |x - (q : ℝ)| ≤ (1 / 100000000 : ℝ)) :
    (expandedComponent q).Contains x := by
  have hl := (abs_le.mp hx).1
  have hu := (abs_le.mp hx).2
  change (((q - 1 / 100000000 : ℚ) : ℝ) ≤ x) ∧
    (x ≤ ((q + 1 / 100000000 : ℚ) : ℝ))
  push_cast
  constructor <;> linarith

theorem componentBoxes_contains (h piece : Fin 4) (cr ci dr di : ℝ)
    (hcentral : piece = 0 → cr = 1 ∧ ci = 0 ∧ dr = 0)
    (hcr : |cr - ((residualCenter h piece).reC : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hci : |ci - ((residualCenter h piece).imC : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hdr : |dr - ((residualCenter h piece).reD : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hdi : |di - ((residualCenter h piece).imD : ℝ)| ≤ (1 / 100000000 : ℝ)) :
    ∀ j, (componentBoxes h piece j).Contains
      (componentValues cr ci dr di j) := by
  by_cases h0 : piece = 0
  · obtain ⟨hc, hi, hd⟩ := hcentral h0
    intro j
    fin_cases j
    · simp [componentBoxes, componentValues, h0, hc,
        Interval.point, Interval.Contains]
    · simp [componentBoxes, componentValues, h0, hi,
        Interval.point, Interval.Contains]
    · simp [componentBoxes, componentValues, h0, hd,
        Interval.point, Interval.Contains]
    · simpa [componentBoxes, componentValues, h0] using
        expandedComponent_contains (residualCenter h piece).imD di hdi
    · simp [componentBoxes, componentValues, h0, Interval.point, Interval.Contains]
    · simp [componentBoxes, componentValues, h0, Interval.point, Interval.Contains]
    · simp [componentBoxes, componentValues, h0, Interval.point, Interval.Contains]
  · intro j
    fin_cases j
    · simpa [componentBoxes, componentValues, h0] using
        expandedComponent_contains (residualCenter h piece).reC cr hcr
    · simpa [componentBoxes, componentValues, h0] using
        expandedComponent_contains (residualCenter h piece).imC ci hci
    · simpa [componentBoxes, componentValues, h0] using
        expandedComponent_contains (residualCenter h piece).reD dr hdr
    · simpa [componentBoxes, componentValues, h0] using
        expandedComponent_contains (residualCenter h piece).imD di hdi
    · simp [componentBoxes, componentValues, h0, Interval.point, Interval.Contains]
    · simp [componentBoxes, componentValues, h0, Interval.point, Interval.Contains]
    · simp [componentBoxes, componentValues, h0, Interval.point, Interval.Contains]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Each coefficient interval lies above the required Bernstein margin. -/
theorem true_coefficient_interval_checks :
    ∀ h piece : Fin 4, ∀ k : Fin 15,
      k.val ≤ residualDegree piece →
        residualCoefficientLower h piece <
          (Expr.bounds (componentBoxes h piece)
            (quadraticExpr (bernsteinBasis h piece k.val))).lower := by
  intro h piece
  fin_cases h <;> fin_cases piece <;> decide +kernel

theorem true_bernstein_coefficient_margin (h piece : Fin 4)
    (cr ci dr di : ℝ) (k : ℕ) (hk : k ≤ residualDegree piece)
    (hv : ∀ j, (componentBoxes h piece j).Contains
      (componentValues cr ci dr di j)) :
    (residualCoefficientLower h piece : ℝ) <
      quadraticValue (bernsteinBasis h piece k) cr ci dr di := by
  have hk15 : k < 15 := by
    have hd := residual_degree_le piece
    omega
  have hq := true_coefficient_interval_checks h piece ⟨k, hk15⟩ hk
  have hr : (residualCoefficientLower h piece : ℝ) <
      ((Expr.bounds (componentBoxes h piece)
        (quadraticExpr (bernsteinBasis h piece k))).lower : ℝ) := by
    exact_mod_cast hq
  have hb := Expr.bounds_sound (componentBoxes h piece)
    (componentValues cr ci dr di) hv
    (quadraticExpr (bernsteinBasis h piece k))
    (quadraticExpr_safe _ _)
  rw [quadraticExpr_value] at hb
  exact lt_of_lt_of_le hr hb.1

theorem true_bernstein_coefficient_pos (h piece : Fin 4)
    (cr ci dr di : ℝ) (k : ℕ) (hk : k ≤ residualDegree piece)
    (hv : ∀ j, (componentBoxes h piece j).Contains
      (componentValues cr ci dr di j)) :
    0 < quadraticValue (bernsteinBasis h piece k) cr ci dr di := by
  have hm := true_bernstein_coefficient_margin h piece cr ci dr di k hk hv
  have hlQ := residual_coefficient_margin h piece
  have hl : (0 : ℝ) < (residualCoefficientLower h piece : ℝ) := by
    have hp : (0 : ℚ) < residualCoefficientLower h piece := by linarith
    exact_mod_cast hp
  exact lt_trans hl hm

noncomputable def rawPolynomial (h : Fin 4) (cr ci dr di x : ℝ) : ℝ :=
  powerSum 14 (fun k => quadraticValue (rawBasis h k) cr ci dr di) x

noncomputable def reducedPolynomial (h piece : Fin 4)
    (cr ci dr di x : ℝ) : ℝ :=
  powerSum (residualDegree piece)
    (fun k => quadraticValue (reducedBasis h piece k) cr ci dr di) x

/-- The actual polynomial from the squared trigonometric residual; no
component has been replaced by its rational center in this definition. -/
noncomputable def residualExpression (h : Fin 4) (cr ci dr di x : ℝ) : ℝ :=
  let n := residualHarmonic h
  let a : ℝ := residualAmplitude h
  a ^ 2 * imagBinomialValue 7 x ^ 2 -
    (1 + x ^ 2) ^ 7 -
    ((cr ^ 2 + ci ^ 2) + 2 * (cr * dr + ci * di) * x +
      (dr ^ 2 + di ^ 2) * x ^ 2) * (1 + x ^ 2) ^ 6 +
    2 * ((cr + dr * x) * realBinomialValue n x -
      (ci + di * x) * imagBinomialValue n x) *
      (1 + x ^ 2) ^ ((13 - n) / 2)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
/-- Four polynomial identities with arbitrary real C,D components. -/
theorem rawPolynomial_eq_residualExpression (h : Fin 4) (cr ci dr di x : ℝ) :
    rawPolynomial h cr ci dr di x = residualExpression h cr ci dr di x := by
  fin_cases h <;>
    norm_num [rawPolynomial, residualExpression, quadraticValue,
      realBinomialValue, imagBinomialValue, powerSum, residualHarmonic,
      residualAmplitude, Rat.cast_def, reduceRatNumerator, reduceRatDenominator,
      Finset.sum_range_succ, Nat.choose] <;> ring

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
/-- The central factor is used only when the exact central equalities hold. -/
theorem rawPolynomial_factor (h piece : Fin 4) (cr ci dr di x : ℝ)
    (hcentral : piece = 0 → cr = 1 ∧ ci = 0 ∧ dr = 0) :
    rawPolynomial h cr ci dr di x =
      (if piece = 0 then x ^ 2 else 1) *
        reducedPolynomial h piece cr ci dr di x := by
  by_cases h0 : piece = 0
  · obtain ⟨hc, hi, hd⟩ := hcentral h0
    subst piece
    rw [hc, hi, hd]
    fin_cases h <;>
      norm_num [rawPolynomial, reducedPolynomial, quadraticValue,
        reducedBasis, residualDegree, powerSum, residualHarmonic,
        residualAmplitude, Rat.cast_def, reduceRatNumerator, reduceRatDenominator,
        Finset.sum_range_succ, Nat.choose] <;> ring
  · simp [rawPolynomial, reducedPolynomial, reducedBasis, residualDegree, h0]

open Finset

private theorem choose_ratio_sum (d j : ℕ) (hj : j ≤ d) (y z : ℝ) :
    (∑ k ∈ range (d + 1), ((d.choose k : ℝ) * (k.choose j : ℝ) / (d.choose j : ℝ)) *
      y ^ k * z ^ (d - k)) = y ^ j * (y + z) ^ (d - j) := by
  let f := fun k => ((d.choose k : ℝ) * (k.choose j : ℝ) / (d.choose j : ℝ)) *
    y ^ k * z ^ (d - k)
  change (∑ k ∈ range (d + 1), f k) = _
  rw [← sum_range_add_sum_Ico f (by omega : j ≤ d + 1)]
  have hzero : ∑ k ∈ range j, f k = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [f, Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
  rw [hzero, zero_add]
  have htranslate := sum_Ico_add' f 0 (d - j + 1) j
  rw [zero_add, show d - j + 1 + j = d + 1 by omega] at htranslate
  rw [← htranslate]
  rw [Nat.Ico_zero_eq_range, add_pow, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkj : j ≤ k + j := by omega
  have hchoose := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_mul (n := d) hkj)
  push_cast at hchoose
  simp only [f, hchoose, Nat.add_sub_cancel, show d - (k + j) = d - j - k by omega, pow_add]
  have hpos : (0 : ℝ) < d.choose j := by exact_mod_cast Nat.choose_pos hj
  field_simp [hpos.ne']

open Linderholm.Certificate

private noncomputable def realBernsteinCoefficient (d : ℕ) (A B : ℝ)
    (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), ((k.choose j : ℝ) / (d.choose j : ℝ)) * (B - A) ^ j *
    (∑ i ∈ range (d + 1), p i * (i.choose j : ℝ) * A ^ (i - j))

private theorem bernsteinExpansion_eq_powerSum (d : ℕ) (A B x : ℝ) (p : ℕ → ℝ) :
    bernsteinExpansion d A B (realBernsteinCoefficient d A B p) x =
      (B - A) ^ d * powerSum d p x := by
  let y := x - A
  let z := B - x
  have hyz : y + z = B - A := by dsimp [y, z]; ring
  have hy : y + A = x := by dsimp [y]; ring
  let q := fun j => ∑ i ∈ range (d + 1), p i * (i.choose j : ℝ) * A ^ (i - j)
  let a := fun j => (B - A) ^ j * q j
  let w := fun k j => ((d.choose k : ℝ) * (k.choose j : ℝ) / (d.choose j : ℝ)) *
    y ^ k * z ^ (d - k)
  calc
    _ = ∑ k ∈ range (d + 1), ∑ j ∈ range (d + 1), a j * w k j := by
      unfold bernsteinExpansion
      apply sum_congr rfl
      intro k hk
      rw [realBernsteinCoefficient, sum_mul]
      have hk' : k ≤ d := by have := mem_range.mp hk; omega
      trans ∑ j ∈ range (k + 1), a j * w k j
      · apply sum_congr rfl
        intro j _
        unfold bernsteinWeight
        dsimp [a, w, q, y, z]
        ring
      · apply sum_subset (range_mono (by omega : k + 1 ≤ d + 1))
        intro j _ hj
        have hkj : k < j := by have := not_lt.mp (mt mem_range.mpr hj); omega
        simp [w, Nat.choose_eq_zero_of_lt hkj]
    _ = ∑ j ∈ range (d + 1), a j * (y ^ j * (y + z) ^ (d - j)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [← mul_sum]
      exact congrArg (a j * ·) (choose_ratio_sum d j (by have := mem_range.mp hj; omega) y z)
    _ = (B - A) ^ d * ∑ j ∈ range (d + 1), q j * y ^ j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hpow : (B - A) ^ j * (B - A) ^ (d - j) = (B - A) ^ d := by
        rw [← pow_add, show j + (d - j) = d by have := mem_range.mp hj; omega]
      rw [hyz]
      dsimp [a]
      linear_combination (q j * y ^ j) * hpow
    _ = _ := by
      congr 1
      unfold powerSum
      simp only [q, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [← hy, add_pow, mul_sum]
      have hi' : i ≤ d := by have := mem_range.mp hi; omega
      trans ∑ j ∈ range (i + 1), p i * (i.choose j : ℝ) * A ^ (i - j) * y ^ j
      · symm
        apply sum_subset (range_mono (by omega : i + 1 ≤ d + 1))
        intro j _ hj
        have hij : i < j := by have := not_lt.mp (mt mem_range.mpr hj); omega
        simp [Nat.choose_eq_zero_of_lt hij]
      · apply sum_congr rfl
        intro j _
        ring

private theorem quadraticValue_bernsteinBasis (h piece : Fin 4) (k : ℕ) (cr ci dr di : ℝ) :
    quadraticValue (bernsteinBasis h piece k) cr ci dr di =
      realBernsteinCoefficient (residualDegree piece) (residualIntervalLower piece)
        (residualIntervalUpper piece) (fun i => quadraticValue (reducedBasis h piece i) cr ci dr di)
        k := by
  let m : Fin 8 → ℝ := ![1, cr, ci, dr, di, cr ^ 2 + ci ^ 2, cr * dr + ci * di, dr ^ 2 + di ^ 2]
  have hq (b : Fin 8 → ℚ) : quadraticValue b cr ci dr di = ∑ r, (b r : ℝ) * m r := by
    simp [quadraticValue, m, Fin.sum_univ_succ, add_assoc]
  simp only [hq, bernsteinBasis, realBernsteinCoefficient, normalizedBernsteinCoefficient]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- The Bernstein expansion of the residual polynomial on its interval. -/
theorem true_bernstein_identity (h piece : Fin 4) (cr ci dr di x : ℝ) :
    ((residualIntervalUpper piece : ℝ) - residualIntervalLower piece) ^
        residualDegree piece * reducedPolynomial h piece cr ci dr di x =
      bernsteinExpansion (residualDegree piece)
        (residualIntervalLower piece) (residualIntervalUpper piece)
        (fun k => quadraticValue (bernsteinBasis h piece k) cr ci dr di) x := by
  simp only [quadraticValue_bernsteinBasis, bernsteinExpansion_eq_powerSum, reducedPolynomial]

theorem reducedPolynomial_pos (h piece : Fin 4) (cr ci dr di x : ℝ)
    (hv : ∀ j, (componentBoxes h piece j).Contains
      (componentValues cr ci dr di j))
    (hx : x ∈ Set.Icc (residualIntervalLower piece : ℝ)
      (residualIntervalUpper piece : ℝ)) :
    0 < reducedPolynomial h piece cr ci dr di x := by
  have habQ := (residual_intervals_ordered piece).2.1
  have hab : (residualIntervalLower piece : ℝ) <
      (residualIntervalUpper piece : ℝ) := by exact_mod_cast habQ
  exact positive_of_bernstein_representation (residualDegree piece)
    (residualIntervalLower piece) (residualIntervalUpper piece)
    (fun k => quadraticValue (bernsteinBasis h piece k) cr ci dr di)
    (reducedPolynomial h piece cr ci dr di) x hab
    (fun k hk => true_bernstein_coefficient_pos h piece cr ci dr di k hk hv)
    hx (true_bernstein_identity h piece cr ci dr di x)

/-- Uniform positivity of the actual residual polynomial over every natural
piece and every C,D in the full prescribed component boxes. -/
theorem true_residual_polynomial_nonneg (h piece : Fin 4) (cr ci dr di x : ℝ)
    (hcentral : piece = 0 → cr = 1 ∧ ci = 0 ∧ dr = 0)
    (hcr : |cr - ((residualCenter h piece).reC : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hci : |ci - ((residualCenter h piece).imC : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hdr : |dr - ((residualCenter h piece).reD : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hdi : |di - ((residualCenter h piece).imD : ℝ)| ≤ (1 / 100000000 : ℝ))
    (hx : x ∈ Set.Icc (residualIntervalLower piece : ℝ)
      (residualIntervalUpper piece : ℝ)) :
    0 ≤ residualExpression h cr ci dr di x := by
  have hv := componentBoxes_contains h piece cr ci dr di hcentral hcr hci hdr hdi
  have hp := (reducedPolynomial_pos h piece cr ci dr di x hv hx).le
  rw [← rawPolynomial_eq_residualExpression,
    rawPolynomial_factor h piece cr ci dr di x hcentral]
  split_ifs
  · exact mul_nonneg (sq_nonneg x) hp
  · simpa using hp

end Linderholm.TrueResidual
