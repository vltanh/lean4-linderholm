module

public import Linderholm.AnalyticBounds

@[expose] public section

noncomputable section

/-!
# Exact scalar absorption in the two local rigidity arguments

This file formalizes the final algebraic absorption steps of the retained
manuscript. The energy estimates and calibration inequalities are explicit
premises. Deriving them from an arbitrary curvature perturbation, and proving
that zero moment forces the heptagon, remain geometric/analytic obligations.

All constants are exact rationals. This is an uncompiled proof draft.
-/

namespace Linderholm.LocalAbsorption

/-- The exact linear energy majorant in the arbitrary-right local proof. -/
theorem right_energy_absorption {T gamma E : ℝ}
    (hT : 0 ≤ T) (hTu : T ≤ 1 / 225)
    (hg : 0 ≤ gamma) (hgu : gamma ≤ T / 2)
    (hE : E ≤ (59 / 250 : ℝ) * T * Real.sqrt T +
      (21 / 5 : ℝ) * T ^ 2 + 35 * gamma * T + 89 * gamma ^ 2) :
    (127 / 100 : ℝ) * E ≤
      (5461 / 125000 : ℝ) * T + (6731 / 15000 : ℝ) * gamma := by
  have hsqrt : Real.sqrt T ≤ (1 / 15 : ℝ) := by
    apply Analytic.le_of_sq_le_sq_right (by norm_num)
    rw [Real.sq_sqrt hT]
    nlinarith
  have hroot := mul_le_mul_of_nonneg_left hsqrt hT
  have hTquad := mul_le_mul_of_nonneg_left hTu hT
  have hmixed := mul_le_mul_of_nonneg_left hTu hg
  have hgquad := mul_le_mul_of_nonneg_left hgu hg
  nlinarith

/-- The scalar competitor inequality can hold only at zero moment and spread. -/
theorem right_competitor_forces_zero {T gamma E lambda : ℝ}
    (hT : 0 ≤ T) (hTu : T ≤ 1 / 225)
    (hg : 0 ≤ gamma) (hgu : gamma ≤ T / 2)
    (hlambda : (32 / 25 : ℝ) ≤ lambda)
    (hE : E ≤ (59 / 250 : ℝ) * T * Real.sqrt T +
      (21 / 5 : ℝ) * T ^ 2 + 35 * gamma * T + 89 * gamma ^ 2)
    (hcompetitor :
      (11 / 250 : ℝ) * T + lambda * gamma ≤ (127 / 100 : ℝ) * E) :
    T = 0 ∧ gamma = 0 := by
  have habsorb := right_energy_absorption hT hTu hg hgu hE
  have hl := mul_le_mul_of_nonneg_right hlambda hg
  have hz : T = 0 := by
    apply le_antisymm _ hT
    nlinarith
  refine ⟨hz, ?_⟩
  rw [hz] at hgu
  linarith

/-- Strict scalar inequality away from the reference moment. -/
theorem right_absorption_strict {T gamma E : ℝ}
    (hT : 0 < T) (hTu : T ≤ 1 / 225)
    (hg : 0 ≤ gamma) (hgu : gamma ≤ T / 2)
    (hE : E ≤ (59 / 250 : ℝ) * T * Real.sqrt T +
      (21 / 5 : ℝ) * T ^ 2 + 35 * gamma * T + 89 * gamma ^ 2) :
    (127 / 100 : ℝ) * E <
      (11 / 250 : ℝ) * T + (32 / 25 : ℝ) * gamma := by
  have h := right_energy_absorption hT.le hTu hg hgu hE
  nlinarith

/-- The exact linear majorant in the isosceles-right local proof. -/
theorem isosceles_energy_absorption {T gamma E : ℝ}
    (hT : 0 ≤ T) (hTu : T ≤ 1 / 700)
    (hg : 0 ≤ gamma) (hgu : gamma ≤ 3 / 5000)
    (hE : E ≤ (9 / 16 : ℝ) * T * Real.sqrt T +
      12 * T ^ 2 + 100 * gamma * T + 200 * gamma ^ 2) :
    (633 / 500 : ℝ) * E ≤
      (1786959 / 36400000 : ℝ) * T + (29118 / 87500 : ℝ) * gamma := by
  have hsqrt : Real.sqrt T ≤ (1 / 26 : ℝ) := by
    apply Analytic.le_of_sq_le_sq_right (by norm_num)
    rw [Real.sq_sqrt hT]
    nlinarith
  have hroot := mul_le_mul_of_nonneg_left hsqrt hT
  have hTquad := mul_le_mul_of_nonneg_left hTu hT
  have hmixed := mul_le_mul_of_nonneg_left hTu hg
  have hgquad := mul_le_mul_of_nonneg_left hgu hg
  nlinarith

/-- The isosceles calibration dominates energy strictly when the moment is
nonzero, as required for uniqueness of a local extremizer. -/
theorem isosceles_absorption_strict {T gamma E : ℝ}
    (hT : 0 < T) (hTu : T ≤ 1 / 700)
    (hg : 0 ≤ gamma) (hgu : gamma ≤ 3 / 5000)
    (hE : E ≤ (9 / 16 : ℝ) * T * Real.sqrt T +
      12 * T ^ 2 + 100 * gamma * T + 200 * gamma ^ 2) :
    (633 / 500 : ℝ) * E < T / 20 + (9 / 10 : ℝ) * gamma := by
  have h := isosceles_energy_absorption hT.le hTu hg hgu hE
  nlinarith

/-- Saturation of the scalar isosceles comparison forces both defect
parameters to vanish. The body-level zero-defect implication is separate. -/
theorem isosceles_competitor_forces_zero {T gamma E : ℝ}
    (hT : 0 ≤ T) (hTu : T ≤ 1 / 700)
    (hg : 0 ≤ gamma) (hgu : gamma ≤ 3 / 5000)
    (hE : E ≤ (9 / 16 : ℝ) * T * Real.sqrt T +
      12 * T ^ 2 + 100 * gamma * T + 200 * gamma ^ 2)
    (hcompetitor : T / 20 + (9 / 10 : ℝ) * gamma ≤
      (633 / 500 : ℝ) * E) :
    T = 0 ∧ gamma = 0 := by
  have habsorb := isosceles_energy_absorption hT hTu hg hgu hE
  constructor
  · apply le_antisymm _ hT
    nlinarith
  · apply le_antisymm _ hg
    nlinarith

end Linderholm.LocalAbsorption
