/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.IsoscelesAliases

/-!
# The first isosceles proximity envelope

Retain the actual invisible harmonics 7, 9, 15, and 17 and bound the
entire remaining invisible series by the first possible denominator 528.
The visible contribution is controlled by the actual global oscillation.
All coefficients and energy caps are obtained from the actual body.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate

namespace Linderholm.IsoscelesProximity

open RealFourier SpectralEnvelope PositiveMoments NearMomentAliases

def fourWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) ^ 2 - 1) - 1 / 528

def fourEnergy (K : ConvexBody) : ℝ :=
  fourWeight 7 * ‖curvatureHarmonic K 7‖ ^ 2 +
    fourWeight 9 * ‖curvatureHarmonic K 9‖ ^ 2 +
    fourWeight 15 * ‖curvatureHarmonic K 15‖ ^ 2 +
    fourWeight 17 * ‖curvatureHarmonic K 17‖ ^ 2

def stageOneUpper (e G : ℝ) : ℝ :=
  (pHi / 2) * (energyHi / 528 + fourWeight 7 * (mHi - e) ^ 2 +
    fourWeight 9 * (24 * kHi * G + 2 * e) ^ 2 +
    fourWeight 15 * (2 * e) ^ 2 +
    fourWeight 17 * (8 * kHi * G + 2 * e) ^ 2) + etaHi * G

theorem invisible_four_modes (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    invisibleWeight K ≤ invisibleEnergy K / 528 + fourEnergy K := by
  let a : ℤ → ℝ := fun m => ‖curvatureCoefficient K (8 * m + 1)‖ ^ 2
  let q (n : ℤ) := ‖curvatureCoefficient K n‖ ^ 2
  let c7 := fourWeight 7 * q 7
  let c9 := fourWeight 9 * q 9
  let c15 := fourWeight 15 * q 15
  let c17 := fourWeight 17 * q 17
  let upper : ℤ → ℝ := fun m => (1 / 528 : ℝ) * a m +
    (if m = -1 then c7 else 0) + (if m = 1 then c9 else 0) +
    (if m = -2 then c15 else 0) + (if m = 2 then c17 else 0)
  have ha := IntegerResidues.class_summable (curvature_sq_summable K hw) 1
  have hu : HasSum upper ((1 / 528 : ℝ) * (∑' m, a m) + c7 + c9 + c15 + c17) :=
    ((((ha.hasSum.mul_left (1 / 528 : ℝ)).add (hasSum_ite_eq (-1 : ℤ) c7)).add
      (hasSum_ite_eq (1 : ℤ) c9)).add (hasSum_ite_eq (-2 : ℤ) c15)).add
        (hasSum_ite_eq (2 : ℤ) c17)
  have hp (m : ℤ) : frequencyWeight K (8 * m + 1) ≤ upper m := by
    by_cases h0 : m = 0
    · subst m
      simp [frequencyWeight, upper, a, curvatureCoefficient, centered_curvature_first_zero K hw]
    · by_cases h7 : m = -1
      · subst m
        norm_num [frequencyWeight, upper, a, c7, q, fourWeight,
          curvatureCoefficient_neg, Complex.norm_conj]
        <;> linarith
      · by_cases h9 : m = 1
        · subst m
          norm_num [frequencyWeight, upper, a, c9, q, fourWeight]
          <;> linarith
        · by_cases h15 : m = -2
          · subst m
            norm_num [frequencyWeight, upper, a, c15, q, fourWeight,
              curvatureCoefficient_neg, Complex.norm_conj]
            <;> linarith
          · by_cases h17 : m = 2
            · subst m
              norm_num [frequencyWeight, upper, a, c17, q, fourWeight]
              <;> linarith
            · have hm : 8 * m + 1 ≤ (-23 : ℤ) ∨ 25 ≤ 8 * m + 1 := by omega
              have hd : 528 ≤ ((8 * m + 1 : ℤ) : ℝ) ^ 2 - 1 := by
                rcases hm with hm | hm
                · have h : ((8 * m + 1 : ℤ) : ℝ) ≤ -23 := by exact_mod_cast hm
                  nlinarith
                · have h : (25 : ℝ) ≤ ((8 * m + 1 : ℤ) : ℝ) := by exact_mod_cast hm
                  nlinarith
              simp only [upper, if_neg h7, if_neg h9, if_neg h15, if_neg h17, add_zero]
              unfold frequencyWeight
              apply (div_le_iff₀ (by linarith [hd])).mpr
              have h := mul_nonneg (sq_nonneg ‖curvatureCoefficient K (8 * m + 1)‖)
                (show 0 ≤ ((8 * m + 1 : ℤ) : ℝ) ^ 2 - 1 - 528 by linarith)
              dsimp [a]
              nlinarith
  have hsum := Summable.tsum_le_tsum hp
    (IntegerResidues.class_summable (frequencyWeight_summable K hw) 1) hu.summable
  rw [hu.tsum_eq] at hsum
  unfold invisibleWeight invisibleEnergy fourEnergy curvatureHarmonic
  simp only [norm_mul, mul_pow]
  norm_num
  dsimp [c7, c9, c15, c17, a, q] at hsum
  simp only [curvatureCoefficient, ← curvatureComplexCoefficient_eq] at hsum ⊢
  linarith

theorem fourEnergy_nonneg (K : ConvexBody) : 0 ≤ fourEnergy K := by
  unfold fourEnergy
  norm_num [fourWeight] <;> positivity

theorem four_energy_envelope (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hG : isoscelesAmplitude K ≤ 1 / 500) :
    areaDeficit K 1 ≤ Real.pi * invisibleCap / 1056 +
      (Real.pi / 2) * fourEnergy K + SpectralEnvelope.amplitudeSlope * isoscelesAmplitude K := by
  have hG0 := (isoscelesAmplitude_bounds K hw).1
  have hE := invisibleEnergy_le K hw
  have hscale : Real.sqrt 2 * isoscelesAmplitude K ≤ (1 / 264 : ℝ) := by
    have h := mul_le_mul sqrt_two_bounds.2 hG hG0
      (by norm_num [sHi] : 0 ≤ sHi)
    norm_num [sHi] at h
    linarith
  have ht := mul_le_mul_of_nonneg_left (sqrt_energy_tangent hE)
    (show 0 ≤ Real.pi * isoscelesAmplitude K / 4 by positivity)
  have hrem := mul_nonneg Real.pi_pos.le
    (mul_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr hscale))
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (invisible_four_modes K hw) (visibleWeight_le K hw))
    (show 0 ≤ Real.pi / 2 by positivity)
  rw [← area_deficit_split K hw] at hsum
  unfold SpectralEnvelope.amplitudeSlope
  nlinarith

theorem first_four_amplitudes (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    ‖curvatureHarmonic K 7‖ ≤ mHi - ActualRecovery.seventhDefect K ∧
    ‖curvatureHarmonic K 9‖ ≤ 24 * kHi * isoscelesAmplitude K + 2 * ActualRecovery.seventhDefect K ∧
    ‖curvatureHarmonic K 15‖ ≤ 2 * ActualRecovery.seventhDefect K ∧
    ‖curvatureHarmonic K 17‖ ≤ 8 * kHi * isoscelesAmplitude K + 2 * ActualRecovery.seventhDefect K := by
  have hG := (isoscelesAmplitude_bounds K hw).1
  have hk := mul_le_mul_of_nonneg_right visible_constant_upper hG
  obtain ⟨h3, h5, _⟩ := VisibleCoefficients.actual_visible_three_five_eleven K hw
  have hthree : ‖curvatureHarmonic K 3‖ ≤ 8 * kHi * isoscelesAmplitude K := by
    norm_num [curvatureHarmonic, norm_mul]
    linarith
  have hfive : ‖curvatureHarmonic K 5‖ ≤ 24 * kHi * isoscelesAmplitude K := by
    norm_num [curvatureHarmonic, norm_mul]
    linarith
  have hseven : ‖curvatureHarmonic K 7‖ ≤ mHi - ActualRecovery.seventhDefect K := by
    have he := ActualRecovery.seventhDefect_eq K hw
    rw [hphase] at he
    simp only [Complex.neg_re, Complex.ofReal_re] at he
    norm_num [curvatureHarmonic, norm_mul]
    linarith [seventh_upper]
  have h9 := actual_alias K hw 2 (by norm_num)
  have h15 := actual_alias K hw 8 (by norm_num)
  have h17 := actual_alias K hw 10 (by norm_num)
  norm_num at h9 h15 h17
  rw [curvatureHarmonic_neg, Complex.norm_conj] at h9
  rw [curvatureHarmonic_one K hw, norm_zero, zero_add] at h15
  exact ⟨hseven, by linarith, h15, by linarith⟩

theorem actual_stage_one_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hG : isoscelesAmplitude K ≤ 1 / 500) :
    areaDeficit K 1 ≤ stageOneUpper (ActualRecovery.seventhDefect K) (isoscelesAmplitude K) := by
  have he := four_energy_envelope K hw hG
  obtain ⟨h7, h9, h15, h17⟩ := first_four_amplitudes K hw hphase
  have h7sq := Analytic.square_monotone (norm_nonneg _) h7
  have h9sq := Analytic.square_monotone (norm_nonneg _) h9
  have h15sq := Analytic.square_monotone (norm_nonneg _) h15
  have h17sq := Analytic.square_monotone (norm_nonneg _) h17
  have hfour : fourEnergy K ≤
      fourWeight 7 * (mHi - ActualRecovery.seventhDefect K) ^ 2 +
      fourWeight 9 * (24 * kHi * isoscelesAmplitude K + 2 * ActualRecovery.seventhDefect K) ^ 2 +
      fourWeight 15 * (2 * ActualRecovery.seventhDefect K) ^ 2 +
      fourWeight 17 * (8 * kHi * isoscelesAmplitude K + 2 * ActualRecovery.seventhDefect K) ^ 2 := by
    unfold fourEnergy
    norm_num [fourWeight] at *
    linarith
  have hprod := mul_le_mul pi_bounds.2 hfour (fourEnergy_nonneg K)
    (by norm_num [pHi] : 0 ≤ pHi)
  have hcap := mul_le_mul pi_bounds.2
    (show invisibleCap ≤ energyHi by
      unfold invisibleCap energyHi; linarith [sqrt_two_bounds.2])
    (show 0 ≤ invisibleCap by unfold invisibleCap; positivity)
    (by norm_num [pHi] : 0 ≤ pHi)
  have heta := mul_le_mul_of_nonneg_right amplitudeSlope_upper (isoscelesAmplitude_bounds K hw).1
  unfold stageOneUpper
  nlinarith

end Linderholm.IsoscelesProximity
