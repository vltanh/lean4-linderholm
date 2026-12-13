/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.IsoscelesFirstExclusion

/-!
# The full-spectrum isosceles proximity exclusion

All odd modes through 69 are retained. The complete remaining Fourier
energy is divided by 71^2-1 = 5040. The finite amplitude table was proved
from actual moments in `IsoscelesAliases`; it is not an assumption here.
Two rational endpoint signs and a convexity identity finish the exclusion.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

open Set
open scoped BigOperators

namespace Linderholm.IsoscelesProximity

def tailWeight (j : ℕ) : ℝ :=
  1 / FiniteEnergyCutoff.denominator j - 1 / 5040

def stageTwoUpper (e G : ℝ) : ℝ :=
  pHi / 20160 + (pHi / 2) * ∑ j ∈ Finset.range 34,
    tailWeight j * amplitude69 (2 * j + 3) e G ^ 2

def stageTwoGap (e G : ℝ) : ℝ := stageTwoUpper e G - required G

theorem tailWeight_nonneg {j : ℕ} (hj : j < 34) : 0 ≤ tailWeight j := by
  have h := FiniteEnergyCutoff.correction_nonneg hj
  norm_num only [FiniteEnergyCutoff.denominator] at h
  simpa only [tailWeight, FiniteEnergyCutoff.denominator] using h

theorem actual_stage_two_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (he : ActualRecovery.seventhDefect K ≤ 7 / 1000) :
    areaDeficit K 1 ≤ stageTwoUpper (ActualRecovery.seventhDefect K) (isoscelesAmplitude K) := by
  have h := FiniteEnergyCutoff.actual_cutoff_amplitude K hw 34
    (fun n => amplitude69 n (ActualRecovery.seventhDefect K) (isoscelesAmplitude K)) (by
      intro j hj
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        actual_amplitudes69 K hw hphase he j (Finset.mem_range.mp hj))
  have hden : FiniteEnergyCutoff.denominator 34 = (5040 : ℝ) := by
    norm_num [FiniteEnergyCutoff.denominator]
  rw [hden] at h
  have hsum : 0 ≤ ∑ j ∈ Finset.range 34,
      tailWeight j * amplitude69 (2 * j + 3) (ActualRecovery.seventhDefect K)
        (isoscelesAmplitude K) ^ 2 := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (tailWeight_nonneg (Finset.mem_range.mp hj)) (sq_nonneg _)
  have hp := mul_le_mul_of_nonneg_right pi_bounds.2 hsum
  unfold stageTwoUpper
  change areaDeficit K 1 ≤ Real.pi / (4 * 5040) + (Real.pi / 2) *
    ∑ j ∈ Finset.range 34, tailWeight j *
      amplitude69 (2 * j + 3) (ActualRecovery.seventhDefect K) (isoscelesAmplitude K) ^ 2 at h
  nlinarith [pi_bounds.2]

def stageTwoG2 : ℝ := (pHi / 2) * ∑ j ∈ Finset.range 34,
    tailWeight j * ((amplitudeVisible (2 * j + 3) : ℝ) * kHi) ^ 2
def stageTwoEG : ℝ := pHi * ∑ j ∈ Finset.range 34,
    tailWeight j * ((amplitudeVisible (2 * j + 3) : ℝ) * kHi) *
      (amplitudeSlope (2 * j + 3) : ℝ)

theorem stageTwo_secant_identity (e u v : ℝ) :
    stageTwoGap e v - stageTwoGap e u = (v - u) *
      ((stageTwoG2 + 1 / (2 * ratioFloor)) * (u + v) + stageTwoEG * e - betaHi / ratioFloor) := by
  norm_num [stageTwoGap, stageTwoUpper, required, stageTwoG2, stageTwoEG,
    amplitude69, amplitudeBase, amplitudeSlope, amplitudeVisible,
    tailWeight, FiniteEnergyCutoff.denominator, Finset.sum_range_succ]
  ring

theorem stageTwo_secant_upper :
    0 ≤ stageTwoG2 + 1 / (2 * ratioFloor) ∧ 0 ≤ stageTwoEG ∧
      (stageTwoG2 + 1 / (2 * ratioFloor)) * (2 / 500) +
        stageTwoEG * (7 / 1000) - betaHi / ratioFloor < 0 := by
  norm_num [stageTwoG2, stageTwoEG, amplitudeSlope, amplitudeVisible,
    tailWeight, FiniteEnergyCutoff.denominator, Finset.sum_range_succ,
    pHi, kHi, betaHi, sHi, ratioFloor]

theorem stageTwo_antitone {e u v : ℝ} (he : e ≤ 7 / 1000) (huv : u ≤ v) (hv : v ≤ 1 / 500) :
    stageTwoGap e v ≤ stageTwoGap e u := by
  have hc := stageTwo_secant_upper
  have hsum : u + v ≤ (2 / 500 : ℝ) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hsum hc.1
  have h2 := mul_le_mul_of_nonneg_left he hc.2.1
  have hcoef : (stageTwoG2 + 1 / (2 * ratioFloor)) * (u + v) +
      stageTwoEG * e - betaHi / ratioFloor ≤ 0 := by linarith [hc.2.2]
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) hcoef
  rw [← stageTwo_secant_identity] at h
  linarith

theorem stageTwo_chord (e₀ G₀ e₁ G₁ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    stageTwoGap ((1 - t) * e₀ + t * e₁) ((1 - t) * G₀ + t * G₁) ≤
      (1 - t) * stageTwoGap e₀ G₀ + t * stageTwoGap e₁ G₁ := by
  have hpoint (j : ℕ) (hj : j ∈ Finset.range 34) :
      tailWeight j * amplitude69 (2 * j + 3) ((1 - t) * e₀ + t * e₁)
        ((1 - t) * G₀ + t * G₁) ^ 2 ≤
      tailWeight j * ((1 - t) * amplitude69 (2 * j + 3) e₀ G₀ ^ 2 +
        t * amplitude69 (2 * j + 3) e₁ G₁ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (tailWeight_nonneg (Finset.mem_range.mp hj))
    have h := affine_square_chord (amplitudeSlope (2 * j + 3))
      ((amplitudeVisible (2 * j + 3) : ℝ) * kHi)
      ((amplitudeBase (2 * j + 3) : ℝ) * mHi) e₀ G₀ e₁ G₁ t ht0 ht1
    convert h using 1 <;> unfold amplitude69 <;> ring
  have hsum := Finset.sum_le_sum hpoint
  have he : (∑ j ∈ Finset.range 34,
      tailWeight j * ((1 - t) * amplitude69 (2 * j + 3) e₀ G₀ ^ 2 +
        t * amplitude69 (2 * j + 3) e₁ G₁ ^ 2)) =
      (1 - t) * (∑ j ∈ Finset.range 34, tailWeight j * amplitude69 (2 * j + 3) e₀ G₀ ^ 2) +
        t * (∑ j ∈ Finset.range 34, tailWeight j * amplitude69 (2 * j + 3) e₁ G₁ ^ 2) := by
    calc
      _ = ∑ j ∈ Finset.range 34,
          ((1 - t) * (tailWeight j * amplitude69 (2 * j + 3) e₀ G₀ ^ 2) +
            t * (tailWeight j * amplitude69 (2 * j + 3) e₁ G₁ ^ 2)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [he] at hsum
  have hsumπ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ pHi / 2 by norm_num [pHi])
  have hleg := affine_square_chord 0 (-1) betaHi e₀ G₀ e₁ G₁ t ht0 ht1
  have hleg' := div_le_div_of_nonneg_right hleg
    (show 0 ≤ 2 * ratioFloor by exact (mul_pos (by norm_num) ratioFloor_pos).le)
  unfold stageTwoGap stageTwoUpper required
  norm_num [pHi, ratioFloor] at *
  nlinarith

theorem stageTwo_left_endpoint : stageTwoGap (1 / 500) (calibrationLine (1 / 500)) < 0 := by
  norm_num [stageTwoGap, stageTwoUpper, required, amplitude69, amplitudeBase, amplitudeSlope,
    amplitudeVisible, tailWeight, FiniteEnergyCutoff.denominator, Finset.sum_range_succ,
    pLo, pHi, sHi, betaHi, ratioFloor, mHi, kHi, calibrationLine, gLo, kappaHi]

theorem stageTwo_right_endpoint : stageTwoGap (7 / 1000) (calibrationLine (7 / 1000)) < 0 := by
  norm_num [stageTwoGap, stageTwoUpper, required, amplitude69, amplitudeBase, amplitudeSlope,
    amplitudeVisible, tailWeight, FiniteEnergyCutoff.denominator, Finset.sum_range_succ,
    pLo, pHi, sHi, betaHi, ratioFloor, mHi, kHi, calibrationLine, gLo, kappaHi]

theorem stageTwo_negative {e G : ℝ} (he : e ∈ Icc (1 / 500 : ℝ) (7 / 1000))
    (hG : G ≤ 1 / 500) (hcal : calibrationLine e ≤ G) : stageTwoGap e G < 0 := by
  have hs := negative_on_affine_segment stageTwoGap stageTwo_chord
    calibrationLine calibrationLine_affine (by norm_num : (1 / 500 : ℝ) < 7 / 1000)
    he stageTwo_left_endpoint stageTwo_right_endpoint
  exact (stageTwo_antitone he.2 hcal hG).trans_lt hs

/-- The entire positive-defect complement of [0,1/500) is excluded. -/
theorem aligned_defect_lt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    ActualRecovery.seventhDefect K < (1 / 500 : ℝ) := by
  have hG := preliminary_amplitude_lt K hw hcomp
  have he := first_defect_lt K hw hphase hcomp
  have hD := actual_stage_two_upper K hw hphase he.le
  have hL := required_le K hw hcomp
  by_contra hn
  have hlo : (1 / 500 : ℝ) ≤ ActualRecovery.seventhDefect K := le_of_not_gt hn
  have h := stageTwo_negative ⟨hlo, he.le⟩ hG.le (calibration_line_le K hw)
  unfold stageTwoGap at h
  linarith

theorem aligned_isosceles_competitor (K : ConvexBody)
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    IsoscelesExtremal (RotationNormalization.alignedBody K) isoscelesConstant := by
  intro T hTi hT
  obtain ⟨U, hU, harea, hUi⟩ := RotationNormalization.pullback_triangle K T hT
  have h := hcomp U (hUi.mpr hTi) hU
  rw [RotationNormalization.aligned_area, ← harea]
  exact h

/-- No phase, symmetry, regularity, or finite-support assumption remains. -/
theorem competitive_proximity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    isoscelesAmplitude K < (1 / 500 : ℝ) ∧
      0 ≤ 2 / Real.pi - 2 * ‖curvatureComplexCoefficient K 1 7‖ ∧
      2 / Real.pi - 2 * ‖curvatureComplexCoefficient K 1 7‖ < (1 / 500 : ℝ) := by
  refine ⟨preliminary_amplitude_lt K hw hcomp,
    sub_nonneg.mpr (SeventhHarmonicBound.actual_curvature_seventh_amplitude K hw), ?_⟩
  have h := aligned_defect_lt (RotationNormalization.alignedBody K)
    (RotationNormalization.aligned_width K hw) (RotationNormalization.aligned_seventh_real K hw)
    (aligned_isosceles_competitor K hcomp)
  simpa only [RotationNormalization.aligned_defect K hw] using h

end Linderholm.IsoscelesProximity
