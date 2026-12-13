/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.MiddleCertificates
public import Linderholm.ResidualCoefficients

/-!
# Actual middle-range constants and exact intersections

All ten vertices are evaluated from their symbolic intersection formulas.
The constant and coordinate boxes in `MiddleCertificates` are discharged
from `RootSpecification`, rather than assumed. Ordinary rational decision
checks are connected to the real expressions by structural soundness.

-/

@[expose] public section
noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Linderholm.MiddleConstants

open IntervalCertificate

def tightAreaBox : Interval :=
  ⟨77194416642937183594 / 10 ^ 20, 77194416642937183600 / 10 ^ 20⟩
def tightHBox : Interval :=
  ⟨119963289294593117110 / 10 ^ 20, 119963289294593120072 / 10 ^ 20⟩
def sBox : Interval :=
  ⟨99377201969694993183 / 10 ^ 20, 99377201969694995061 / 10 ^ 20⟩
def scaleBox : Interval :=
  ⟨141863808712785861839 / 10 ^ 20, 141863808712785863179 / 10 ^ 20⟩
def amplitudeBox : Interval :=
  ⟨637206803114116965 / 10 ^ 20, 637206803114120612 / 10 ^ 20⟩
def tightSqrtTwoBox : Interval :=
  ⟨141421356237309504880 / 10 ^ 20, 141421356237309504881 / 10 ^ 20⟩

def aspectScale (z : ℝ) : ℝ := Real.sqrt (2 / heptagonS z)
def referenceMean (z : ℝ) : ℝ := (1 + (1 + z) / HeptagonRoot.U z) / 2
def referenceAmplitude (z : ℝ) : ℝ := referenceMean z - heptagonH z

def baseAreaExpr : Expr := (Expr.var 0 - 7 * Expr.var 1 / Expr.var 2) / 2
def baseHExpr : Expr := (Expr.var 4 + Expr.var 3 - Expr.var 5) / Expr.var 4
def baseSExpr : Expr := 2 * Expr.var 3 / (1 + Expr.var 3 * Expr.var 3)
def baseAmplitudeExpr : Expr :=
  (1 + (1 + Expr.var 3) / Expr.var 4) / 2 - baseHExpr
def baseScaleSquaredExpr : Expr := 2 / baseSExpr

def geometryExpr : Fin 4 → Expr :=
  ![baseAreaExpr, baseHExpr, baseSExpr, baseAmplitudeExpr]
def geometryBox : Fin 4 → Interval :=
  ![tightAreaBox, tightHBox, sBox, amplitudeBox]
def geometryValue (z : ℝ) : Fin 4 → ℝ :=
  ![heptagonArea, heptagonH z, heptagonS z, referenceAmplitude z]

theorem geometryExpr_value (z : ℝ) (i : Fin 4) :
    Expr.value (ResidualCoefficients.inputValues z) (geometryExpr i) = geometryValue z i := by
  fin_cases i <;>
    simp [geometryExpr, geometryValue, baseAreaExpr, baseHExpr, baseSExpr,
      baseAmplitudeExpr, Expr.value, ResidualCoefficients.inputValues,
      heptagonArea, heptagonH, heptagonS_formula, Real.tan_eq_sin_div_cos,
      HeptagonRoot.U, HeptagonRoot.V, referenceAmplitude, referenceMean,
      pow_two, div_eq_mul_inv] <;> ring

theorem geometry_checks : ∀ i : Fin 4,
    Expr.safe ResidualCoefficients.inputBoxes (geometryExpr i) = true ∧
      (geometryBox i).lower ≤
        (Expr.bounds ResidualCoefficients.inputBoxes (geometryExpr i)).lower ∧
      (Expr.bounds ResidualCoefficients.inputBoxes (geometryExpr i)).upper ≤
        (geometryBox i).upper := by
  decide +kernel

theorem geometry_contained {z : ℝ} (hz : RootSpecification z) (i : Fin 4) :
    (geometryBox i).Contains (geometryValue z i) := by
  have h := Expr.bounds_sound ResidualCoefficients.inputBoxes
    (ResidualCoefficients.inputValues z) (ResidualCoefficients.input_values_contained hz)
    (geometryExpr i) (geometry_checks i).1
  rw [geometryExpr_value] at h
  have hl : ((geometryBox i).lower : ℝ) ≤
      (Expr.bounds ResidualCoefficients.inputBoxes (geometryExpr i)).lower := by
    exact_mod_cast (geometry_checks i).2.1
  have hu : ((Expr.bounds ResidualCoefficients.inputBoxes (geometryExpr i)).upper : ℝ) ≤
      (geometryBox i).upper := by exact_mod_cast (geometry_checks i).2.2
  exact ⟨hl.trans h.1, h.2.trans hu⟩

theorem scale_checks :
    Expr.safe ResidualCoefficients.inputBoxes baseScaleSquaredExpr = true ∧
    0 ≤ scaleBox.lower ∧ 0 ≤ scaleBox.upper ∧
    scaleBox.lower ^ 2 ≤
      (Expr.bounds ResidualCoefficients.inputBoxes baseScaleSquaredExpr).lower ∧
    (Expr.bounds ResidualCoefficients.inputBoxes baseScaleSquaredExpr).upper ≤
      scaleBox.upper ^ 2 := by
  decide +kernel

theorem scale_contained {z : ℝ} (hz : RootSpecification z) :
    scaleBox.Contains (aspectScale z) := by
  have h := Expr.bounds_sound ResidualCoefficients.inputBoxes
    (ResidualCoefficients.inputValues z) (ResidualCoefficients.input_values_contained hz)
    baseScaleSquaredExpr scale_checks.1
  have he : Expr.value (ResidualCoefficients.inputValues z) baseScaleSquaredExpr =
      2 / heptagonS z := by
    simp [baseScaleSquaredExpr, baseSExpr, Expr.value,
      ResidualCoefficients.inputValues, heptagonS_formula, pow_two, div_eq_mul_inv]
  rw [he] at h
  exact HeptagonEnclosures.sqrt_contains h scale_checks.2.1 scale_checks.2.2.1
    scale_checks.2.2.2.1 scale_checks.2.2.2.2

theorem sqrtTwo_contained : tightSqrtTwoBox.Contains (Real.sqrt 2) := by
  apply HeptagonEnclosures.sqrt_contains (Interval.point_contains (2 : ℚ))
  all_goals norm_num [tightSqrtTwoBox, Interval.point]

def boxes : Fin 7 → Interval :=
  ![HeptagonEnclosures.pi20Box, tightSqrtTwoBox, tightAreaBox,
    tightHBox, scaleBox, amplitudeBox, sBox]
def values (z : ℝ) : Fin 7 → ℝ :=
  ![Real.pi, Real.sqrt 2, heptagonArea, heptagonH z,
    aspectScale z, referenceAmplitude z, heptagonS z]

theorem values_contained {z : ℝ} (hz : RootSpecification z) :
    ∀ i : Fin 7, (boxes i).Contains (values z i) := by
  intro i
  fin_cases i
  · exact HeptagonEnclosures.pi_contains
  · exact sqrtTwo_contained
  · simpa [boxes, values, geometryBox, geometryValue] using geometry_contained hz 0
  · simpa [boxes, values, geometryBox, geometryValue] using geometry_contained hz 1
  · exact scale_contained hz
  · simpa [boxes, values, geometryBox, geometryValue] using geometry_contained hz 3
  · simpa [boxes, values, geometryBox, geometryValue] using geometry_contained hz 2

def kExpr : Expr := 4 * (Expr.var 1 - 1) / (Expr.var 0 * Expr.var 1)
def kappaExpr : Expr := 81 * Expr.var 0 / 14000
def offsetExpr : Expr := 1 + 1 / Expr.var 1 - Expr.var 4 * Expr.var 3
def denominatorExpr : Fin 3 → Expr :=
  ![1063 / 4 - 30 * kExpr * Expr.var 4,
    300 - 56 * kExpr * Expr.var 4,
    137 / 4 - 26 * kExpr * Expr.var 4]
def slopeNumeratorExpr : Fin 3 → Expr :=
  ![173 / 400 - 30 * kExpr * Expr.var 4 * kappaExpr,
    3 / 10 - 56 * kExpr * Expr.var 4 * kappaExpr,
    -(53 / 400) - 26 * kExpr * Expr.var 4 * kappaExpr]
def interceptNumeratorExpr : Fin 3 → Expr :=
  ![30 * kExpr * offsetExpr, 56 * kExpr * offsetExpr, 26 * kExpr * offsetExpr]
def intersectionLineExpr (j : Fin 3) (e : Expr) : Expr :=
  (slopeNumeratorExpr j * e + interceptNumeratorExpr j) / denominatorExpr j
def crossingExpr : Expr :=
  (interceptNumeratorExpr 1 * denominatorExpr 0 -
    interceptNumeratorExpr 0 * denominatorExpr 1) /
  (slopeNumeratorExpr 0 * denominatorExpr 1 -
    slopeNumeratorExpr 1 * denominatorExpr 0)
def thresholdLineExpr (e : Expr) : Expr :=
  (Expr.var 1 / 288 - offsetExpr + Expr.var 4 * kappaExpr * e) / Expr.var 4
def topLineExpr (e : Expr) : Expr := 9 / 1000 - Expr.var 5 + kappaExpr * e
def balanceExpr (e g : Expr) : Expr := offsetExpr - Expr.var 4 * kappaExpr * e + Expr.var 4 * g

def epsilonExpr : Fin 10 → Expr :=
  ![3 / 40, 1 / 6, 3 / 40, crossingExpr, 1 / 6,
    3 / 40, 3 / 40, 1 / 6, 3 / 40, 1 / 6]
def gammaExpr : Fin 10 → Expr :=
  ![0, 0, intersectionLineExpr 0 (3 / 40),
    intersectionLineExpr 0 crossingExpr, intersectionLineExpr 1 (1 / 6),
    intersectionLineExpr 2 (3 / 40), thresholdLineExpr (3 / 40),
    thresholdLineExpr (1 / 6), topLineExpr (3 / 40), topLineExpr (1 / 6)]
def balancedExpr (v : Fin 10) : Expr := balanceExpr (epsilonExpr v) (gammaExpr v)

/-- Coordinates are exact algebraic expressions in the exact root. -/
def epsilonCoordinate (z : ℝ) (v : Fin 10) : ℝ := Expr.value (values z) (epsilonExpr v)
def gammaCoordinate (z : ℝ) (v : Fin 10) : ℝ := Expr.value (values z) (gammaExpr v)
def balancedCoordinate (z : ℝ) (v : Fin 10) : ℝ := Expr.value (values z) (balancedExpr v)

theorem vertex_checks : ∀ v : Fin 10,
    Expr.safe boxes (epsilonExpr v) = true ∧
    (IntervalCertificate.epsilonBox v).lower ≤ (Expr.bounds boxes (epsilonExpr v)).lower ∧
    (Expr.bounds boxes (epsilonExpr v)).upper ≤ (IntervalCertificate.epsilonBox v).upper ∧
    Expr.safe boxes (gammaExpr v) = true ∧
    (IntervalCertificate.gammaBox v).lower ≤ (Expr.bounds boxes (gammaExpr v)).lower ∧
    (Expr.bounds boxes (gammaExpr v)).upper ≤ (IntervalCertificate.gammaBox v).upper ∧
    Expr.safe boxes (balancedExpr v) = true ∧
    (IntervalCertificate.balancedGBox v).lower ≤ (Expr.bounds boxes (balancedExpr v)).lower ∧
    (Expr.bounds boxes (balancedExpr v)).upper ≤ (IntervalCertificate.balancedGBox v).upper := by
  decide +kernel

theorem enclosed_by {z : ℝ} (hz : RootSpecification z) (e : Expr) (I : Interval)
    (hs : Expr.safe boxes e = true)
    (hl : I.lower ≤ (Expr.bounds boxes e).lower)
    (hu : (Expr.bounds boxes e).upper ≤ I.upper) :
    I.Contains (Expr.value (values z) e) := by
  have h := Expr.bounds_sound boxes (values z) (values_contained hz) e hs
  have hl' : (I.lower : ℝ) ≤ (Expr.bounds boxes e).lower := by exact_mod_cast hl
  have hu' : ((Expr.bounds boxes e).upper : ℝ) ≤ I.upper := by exact_mod_cast hu
  exact ⟨hl'.trans h.1, h.2.trans hu'⟩

theorem coordinates_contained {z : ℝ} (hz : RootSpecification z) (v : Fin 10) :
    (IntervalCertificate.epsilonBox v).Contains (epsilonCoordinate z v) ∧
    (IntervalCertificate.gammaBox v).Contains (gammaCoordinate z v) ∧
    (IntervalCertificate.balancedGBox v).Contains (balancedCoordinate z v) := by
  obtain ⟨he, hel, heu, hg, hgl, hgu, hb, hbl, hbu⟩ := vertex_checks v
  exact ⟨enclosed_by hz _ _ he hel heu, enclosed_by hz _ _ hg hgl hgu,
    enclosed_by hz _ _ hb hbl hbu⟩

theorem constant_narrowing_checks :
    IntervalCertificate.piBox.lower ≤ HeptagonEnclosures.pi20Box.lower ∧
    HeptagonEnclosures.pi20Box.upper ≤ IntervalCertificate.piBox.upper ∧
    IntervalCertificate.sqrtTwoBox.lower ≤ tightSqrtTwoBox.lower ∧
    tightSqrtTwoBox.upper ≤ IntervalCertificate.sqrtTwoBox.upper ∧
    IntervalCertificate.areaBox.lower ≤ tightAreaBox.lower ∧
    tightAreaBox.upper ≤ IntervalCertificate.areaBox.upper ∧
    IntervalCertificate.hBox.lower ≤ tightHBox.lower ∧
    tightHBox.upper ≤ IntervalCertificate.hBox.upper := by
  decide +kernel

theorem constant_boxes {z : ℝ} (hz : RootSpecification z) :
    IntervalCertificate.piBox.Contains Real.pi ∧
    IntervalCertificate.sqrtTwoBox.Contains (Real.sqrt 2) ∧
    IntervalCertificate.areaBox.Contains heptagonArea ∧
    IntervalCertificate.hBox.Contains (heptagonH z) := by
  obtain ⟨hpl, hpu, hsl, hsu, hal, hau, hhl, hhu⟩ := constant_narrowing_checks
  have hp := values_contained hz 0
  have hs := values_contained hz 1
  have hA := values_contained hz 2
  have hH := values_contained hz 3
  dsimp [boxes, values] at hp hs hA hH
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ((Rat.cast_le (K := ℝ)).mpr hpl).trans hp.1
  · exact hp.2.trans (by exact_mod_cast hpu)
  · exact ((Rat.cast_le (K := ℝ)).mpr hsl).trans hs.1
  · exact hs.2.trans (by exact_mod_cast hsu)
  · exact ((Rat.cast_le (K := ℝ)).mpr hal).trans hA.1
  · exact hA.2.trans (by exact_mod_cast hau)
  · exact ((Rat.cast_le (K := ℝ)).mpr hhl).trans hH.1
  · exact hH.2.trans (by exact_mod_cast hhu)

/-- All seventeen true polygon/branch incidences have a strict margin.
Only the exact aspect-root specification remains as a premise. -/
theorem actual_vertex_gap_margin {z : ℝ} (hz : RootSpecification z) (i : Fin 17) :
    IntervalCertificate.middleGap (IntervalCertificate.incidenceHigh i)
      (IntervalCertificate.incidenceCap i) Real.pi (Real.sqrt 2)
      heptagonArea (heptagonH z)
      (epsilonCoordinate z (IntervalCertificate.incidenceVertex i))
      (gammaCoordinate z (IntervalCertificate.incidenceVertex i))
      (balancedCoordinate z (IntervalCertificate.incidenceVertex i)) <
        -(1 / 25000 : ℝ) := by
  obtain ⟨hp, hs, hA, hH⟩ := constant_boxes hz
  obtain ⟨he, hg, hb⟩ := coordinates_contained hz (IntervalCertificate.incidenceVertex i)
  exact IntervalCertificate.middle_vertex_gap_margin i _ _ _ _ _ _ _ hp hs hA hH he hg hb

end Linderholm.MiddleConstants
