/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.IsoscelesSampleResponse
public import Linderholm.IsoscelesResponseConstants
public import Linderholm.SwitchPotentialPairing

/-!
# Actual isosceles switch-mass recovery and local energy

The exact active response multipliers recover the two nonrigid mass modes.
Closure and seventh-phase alignment recover the remaining two. The full
mass energy, actual primitive energy, and actual cross term then give the
local energy envelope with no analytic estimates left as hypotheses.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

namespace Linderholm.IsoscelesLocalResponse

open SwitchPrimitive DihedralAverage Certificate

theorem actual_third_fifth_mass_bounds (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 3 ≤
      (12 / 5 : ℝ) * localMoment K + 12 * isoSpread K ∧
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 5 ≤
      (36 / 5 : ℝ) * localMoment K + 36 * isoSpread K := by
  have h0 := multiplier_mass_le K hw 0
  have h1 := multiplier_mass_le K hw 1
  have hl (j : Fin 2) := mul_le_mul_of_nonneg_right (switch_lower j)
    (SwitchMass.amplitude_nonneg (SwitchMass.bodyMasses K)
      (residualHarmonic (LocalResponse.residualIndex j) : ℤ))
  have hl0 := hl 0
  have hl1 := hl 1
  rw [← multiplier_norm] at hl0 hl1
  norm_num only [switchLower, LocalResponse.residualIndex, residualHarmonic,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.val_zero, Fin.val_one,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h0 h1 hl0 hl1
  constructor <;> nlinarith

theorem first_seventh_mass_rational (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 ≤ localMoment K / 3 ∧
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 7 ≤ 7 * localMoment K / 3 := by
  have hπ : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hT := localMoment_nonneg K hw
  constructor
  · exact (actual_first_mass_bound K hw).trans
      (div_le_div_of_nonneg_left hT (by norm_num) hπ)
  · exact (actual_seventh_mass_bound K hw hphase).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hπ)

theorem actual_max_mass_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    maxMass K ≤ (1221 / 245 : ℝ) * localMoment K + (1056 / 49 : ℝ) * isoSpread K := by
  obtain ⟨h1, h7⟩ := first_seventh_mass_rational K hw hphase
  obtain ⟨h3, h5⟩ := actual_third_fifth_mass_bounds K hw
  have hT := localMoment_nonneg K hw
  have hg := isoSpread_nonneg K hw
  have hπ : Real.pi ≤ (22 / 7 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsum : SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 +
      SwitchMass.amplitude (SwitchMass.bodyMasses K) 3 +
      SwitchMass.amplitude (SwitchMass.bodyMasses K) 5 +
      SwitchMass.amplitude (SwitchMass.bodyMasses K) 7 / 2 ≤
      (111 / 10 : ℝ) * localMoment K + 48 * isoSpread K := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hsum (show 0 ≤ Real.pi / 7 by positivity)
  have hTπ := mul_le_mul_of_nonneg_right hπ hT
  have hgπ := mul_le_mul_of_nonneg_right hπ hg
  have hbound : (Real.pi / 7) *
      (SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 +
       SwitchMass.amplitude (SwitchMass.bodyMasses K) 3 +
       SwitchMass.amplitude (SwitchMass.bodyMasses K) 5 +
       SwitchMass.amplitude (SwitchMass.bodyMasses K) 7 / 2) ≤
      (1221 / 245 : ℝ) * localMoment K + (1056 / 49 : ℝ) * isoSpread K := by nlinarith
  unfold maxMass
  apply Finset.sup'_le
  intro j _
  exact (SwitchMass.mass_abs_le_amplitudes (SwitchMass.bodyMasses K) j).trans hbound

theorem mass_energy_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    SwitchMass.energy (SwitchMass.bodyMasses K) ≤
      (76093 / 11250 : ℝ) * localMoment K ^ 2 +
      (8172 / 125 : ℝ) * isoSpread K * localMoment K + (4086 / 25 : ℝ) * isoSpread K ^ 2 := by
  obtain ⟨h1, h7⟩ := first_seventh_mass_rational K hw hphase
  obtain ⟨h3, h5⟩ := actual_third_fifth_mass_bounds K hw
  have h1s := Analytic.square_monotone (SwitchMass.amplitude_nonneg _ 1) h1
  have h3s := Analytic.square_monotone (SwitchMass.amplitude_nonneg _ 3) h3
  have h5s := Analytic.square_monotone (SwitchMass.amplitude_nonneg _ 5) h5
  have h7s := Analytic.square_monotone (SwitchMass.amplitude_nonneg _ 7) h7
  have h := SwitchMass.energy_le (SwitchMass.bodyMasses K)
  nlinarith

theorem potential_slope_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    SwitchPotentialPairing.potentialSlope K ≤
      (933 / 250 : ℝ) * localMoment K + (369 / 25 : ℝ) * isoSpread K := by
  have h1 := mul_le_mul_of_nonneg_left (actual_first_mass_bound K hw)
    (show 0 ≤ Real.pi / 2 by positivity)
  have he : (Real.pi / 2) * (localMoment K / Real.pi) = localMoment K / 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [he] at h1
  have h7 := (first_seventh_mass_rational K hw hphase).2
  obtain ⟨h3, h5⟩ := actual_third_fifth_mass_bounds K hw
  unfold SwitchPotentialPairing.potentialSlope
  nlinarith

theorem primitive_energy_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    residualEnergy K ≤ localMoment K * Real.sqrt (localMoment K) / 3 + localMoment K ^ 2 / 24 := by
  have hπ : 1 / (8 * Real.pi) ≤ (1 / 24 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).mpr
    linarith [Real.pi_gt_d6]
  have hscaled := mul_le_mul_of_nonneg_right hπ (sq_nonneg (localMoment K))
  have h := residualEnergy_mass_free K hw
  nlinarith

/-- A slightly stronger exact intermediate estimate than the manuscript's
rounded envelope, using the proved mass-free primitive estimate. -/
theorem actual_energy_rational (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    CurvaturePerturbationEnergy.actualEnergy K ≤
      localMoment K * Real.sqrt (localMoment K) / 3 +
      (474187 / 45000 : ℝ) * localMoment K ^ 2 +
      (10017 / 125 : ℝ) * isoSpread K * localMoment K + (4086 / 25 : ℝ) * isoSpread K ^ 2 := by
  have h := SwitchPotentialPairing.actual_energy_upper K hw
  have hm := mass_energy_upper K hw hphase
  have hp := primitive_energy_upper K hw
  have hc := mul_le_mul_of_nonneg_right (potential_slope_upper K hw hphase) (localMoment_nonneg K hw)
  nlinarith

/-- The actual local isosceles energy bound used by scalar absorption. -/
theorem actual_energy_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    CurvaturePerturbationEnergy.actualEnergy K ≤
      (9 / 16 : ℝ) * localMoment K * Real.sqrt (localMoment K) +
      12 * localMoment K ^ 2 + 100 * isoSpread K * localMoment K + 200 * isoSpread K ^ 2 := by
  have h := actual_energy_rational K hw hphase
  have hroot := mul_nonneg (localMoment_nonneg K hw) (Real.sqrt_nonneg (localMoment K))
  have hcross := mul_nonneg (isoSpread_nonneg K hw) (localMoment_nonneg K hw)
  nlinarith [sq_nonneg (localMoment K), sq_nonneg (isoSpread K)]

end Linderholm.IsoscelesLocalResponse
