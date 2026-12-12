module

public import Mathlib

/-!
# Compared supporting results for the constant-width hand proof

UNCOMPILED DRAFT. This Challenge intentionally compares supporting results:
the sharp octagonal projection bound, twelve rational near endpoints,
sixteen rational-center residual polynomials, and the actual far-range
quartic. It does not assert the geometric sharp constant-width theorem.

The full geometric target is separately and explicitly defined in
Linderholm/Definitions.lean. Its missing geometric/Fourier proof is disclosed
in FORMALIZATION_STATUS.md. A successful comparison of this file would not
prove that larger target.

All definitions needed for these statements are supplied below. The only
import is canonical Mathlib. Deliberate theorem stubs occur only here.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Linderholm.Octagonal

/-- First coordinate of the eight-point frequency-one projection, for inputs scaled into the unit cube. -/
noncomputable def projectionA (x₀ x₁ x₃ : ℝ) : ℝ :=
  (x₀ + (x₁ - x₃) * Real.sqrt 2 / 2) / 4

/-- Second coordinate of the same projection. -/
noncomputable def projectionB (x₁ x₂ x₃ : ℝ) : ℝ :=
  (x₂ + (x₁ + x₃) * Real.sqrt 2 / 2) / 4

end Linderholm.Octagonal

namespace Linderholm.Certificate

/-- Evaluation of a finite power expansion of degree at most d. -/
noncomputable def powerSum (d : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), c k * x ^ k

/-- Rational lower endpoint used for pi in the near-range arithmetic. -/
def nearPiLower : ℚ := 31415926 / 10000000

/-- Rational upper endpoint used for pi in the near-range arithmetic. -/
def nearPiUpper : ℚ := 31415927 / 10000000

/-- Rational upper endpoint used for 2/pi. -/
def nearMUpper : ℚ := 3183099 / 5000000

/-- Rational upper endpoint used for the width-one heptagon area. -/
def nearAreaUpper : ℚ := 3859721 / 5000000

/-- Rational lower endpoint used for the heptagon triangle numerator. -/
def nearHLower : ℚ := 1499541 / 1250000

/-- Rational upper replacement of the active-average slope 81*pi/14000. -/
def nearKappaUpper : ℚ := 81 * nearPiUpper / 14000

/-- The four endpoint rows use Parseval cutoffs 37, 37, 21, 21. -/
def nearCutoff : Fin 4 → ℕ := ![37, 37, 21, 21]

/-- Seventh-harmonic deficit values at the four endpoint rows. -/
def nearEpsilon : Fin 4 → ℚ := ![1 / 160, 1 / 20, 1 / 20, 3 / 40]

/-- The three exact cap-switch values of Gamma/epsilon. -/
def nearSlope : Fin 3 → ℚ := ![0, 23 / 6725, 19 / 4340]

/-- Rational cap on a retained odd harmonic; the default zero is unused. -/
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

/-- The explicit rational upper-gap expression of hand-proof equations (7)-(8). -/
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

/-- Exact rational real and imaginary coordinates of a residual pair C,D. -/
structure ResidualCenter where
  reC : ℚ
  imC : ℚ
  reD : ℚ
  imD : ℚ
  deriving DecidableEq

/-- The four recovery harmonics, in order: 3,5,9,11. -/
def residualHarmonic : Fin 4 → ℕ := ![3, 5, 9, 11]

/-- The target residual amplitude for each harmonic. -/
def residualAmplitude : Fin 4 → ℚ := ![1 / 20, 3 / 25, 6 / 5, 11 / 10]

/-- The sixteen rational centers printed in the hand-proof companion. -/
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

/-- Rational outward lower endpoints of the four natural pieces. -/
def residualIntervalLower : Fin 4 → ℚ :=
  ![0, 65014390482 / 1000000000000,
    103475816903 / 1000000000000, 121888923890 / 1000000000000]

/-- Rational outward upper endpoints of the four natural pieces. -/
def residualIntervalUpper : Fin 4 → ℚ :=
  ![65014390483 / 1000000000000, 103475816904 / 1000000000000,
    121888923891 / 1000000000000, 228243474391 / 1000000000000]

/-- Coefficient of degree k in the real part of (1+iX)^n. -/
def realBinomialCoefficient (n k : ℕ) : ℚ :=
  if k % 2 = 0 then (Nat.choose n k : ℚ) * (-1) ^ (k / 2) else 0

/-- Coefficient of degree k in the imaginary part of (1+iX)^n. -/
def imagBinomialCoefficient (n k : ℕ) : ℚ :=
  if k % 2 = 1 then (Nat.choose n k : ℚ) * (-1) ^ ((k - 1) / 2) else 0

/-- The real binomial polynomial evaluated at x. -/
noncomputable def realBinomialValue (n : ℕ) (x : ℝ) : ℝ :=
  powerSum n (fun k => (realBinomialCoefficient n k : ℝ)) x

/-- The imaginary binomial polynomial evaluated at x. -/
noncomputable def imagBinomialValue (n : ℕ) (x : ℝ) : ℝ :=
  powerSum n (fun k => (imagBinomialCoefficient n k : ℝ)) x

/-- The full real residual polynomial from equation (23), at rational C,D centers. -/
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

end Linderholm.Certificate

namespace Linderholm.Far

/-- Exact rational comparison constant 1.875962, below the proposed sharp ratio. -/
def c₀ : ℝ := 937981 / 500000

/-- Positive fourth-power coefficient 1/(51200*c0) of the far quartic. -/
def q₄ : ℝ := 1 / (51200 * c₀)

/-- Constant term of the far-range quartic, with p standing for pi and s for sqrt(2). -/
def actualBase (p s : ℝ) : ℝ :=
  p * ((2 + s) / 8) / 448 - p / 4 + ((1 + s) / 2) ^ 2 / c₀

/-- Second-power coefficient of the far-range quartic. -/
def actualQ₂ (p s : ℝ) : ℝ :=
  11 * p / 1344 + (p * (s - 1) / 8) / 160 -
    2 * ((1 + s) / 2) / (160 * s * c₀)

/-- The seventh harmonic amplitude p-dependent expression 2/p - epsilon. -/
def actualX (p ε : ℝ) : ℝ := 2 / p - ε

/-- The squared ninth-harmonic majorant used in the far-range quartic. -/
def actualInner (p s ε : ℝ) : ℝ :=
  s * ε + (((80 * s - 32) / p) / 160) * actualX p ε ^ 2

/-- The exact far-range gap polynomial F in the hand-proof companion. -/
def actual (p s ε : ℝ) : ℝ :=
  actualBase p s + actualQ₂ p s * actualX p ε ^ 2 +
    q₄ * actualX p ε ^ 4 + (9 * p / 2240) * actualInner p s ε ^ 2

end Linderholm.Far

namespace Linderholm.PalomarDraft

/-- Sharp finite-dimensional octagonal projection inequality. -/
theorem octagonal_projection_bound {x₀ x₁ x₂ x₃ : ℝ}
    (h₀ : |x₀| ≤ 1) (h₁ : |x₁| ≤ 1)
    (h₂ : |x₂| ≤ 1) (h₃ : |x₃| ≤ 1) :
    Octagonal.projectionA x₀ x₁ x₃ ^ 2 + Octagonal.projectionB x₁ x₂ x₃ ^ 2 ≤
      (2 + Real.sqrt 2) / 8 := by
  sorry

/-- All twelve actual outward-rational endpoint substitutions are negative. -/
theorem near_rational_endpoints (row : Fin 4) (column : Fin 3) :
    Certificate.nearRationalUpper (Certificate.nearCutoff row)
      (Certificate.nearEpsilon row) (Certificate.nearSlope column) < 0 := by
  sorry

/-- Each exact rational-center residual expression is nonnegative on the
whole corresponding interval. True transcendental centers are not asserted. -/
theorem residual_center_positivity (h piece : Fin 4) (x : ℝ)
    (hx : x ∈ Set.Icc (Certificate.residualIntervalLower piece : ℝ)
      (Certificate.residualIntervalUpper piece : ℝ)) :
    0 ≤ Certificate.rawResidualExpression h piece x := by
  sorry

/-- The actual pi/sqrt-two far quartic is negative on its whole interval.
The geometric reduction to this quartic is not part of this statement. -/
theorem far_range_quartic_negative {ε : ℝ}
    (hε : ε ∈ Set.Icc (1 / 6 : ℝ) (2 / 5)) :
    Far.actual Real.pi (Real.sqrt 2) ε < 0 := by
  sorry

end Linderholm.PalomarDraft
