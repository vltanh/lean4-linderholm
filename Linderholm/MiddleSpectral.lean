/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SpectralEnvelope
public import Linderholm.VisibleCoefficients
public import Linderholm.ActualRecovery
public import Linderholm.MiddleBalance

/-!
# The actual-body middle-range envelopes

The invisible Fourier tail is bounded after retaining frequencies 7, 9,
and 15. The visible part is controlled by the actual support amplitude.
The two scalar envelopes follow by a tangent inequality and completion of
a square. The three ninth-harmonic caps are derived from the actual
positive moments, recovery estimates, and visible coefficients.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Linderholm.MiddleSpectral

open RealFourier SpectralEnvelope

def ninthEnergy (K : ConvexBody) : ℝ := 4 * ‖curvatureCoefficient K 9‖ ^ 2
def fifteenthEnergy (K : ConvexBody) : ℝ := 4 * ‖curvatureCoefficient K 15‖ ^ 2

/-- Every remaining invisible frequency has absolute value at least 17. -/
theorem invisibleWeight_three_modes (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    invisibleWeight K ≤ invisibleEnergy K / 288 + 5 * seventhEnergy K / 288 +
      13 * ninthEnergy K / 1440 + fifteenthEnergy K / 1008 := by
  let a : ℤ → ℝ := fun m => ‖curvatureCoefficient K (8 * m + 1)‖ ^ 2
  let a7 := ‖curvatureCoefficient K 7‖ ^ 2
  let a9 := ‖curvatureCoefficient K 9‖ ^ 2
  let a15 := ‖curvatureCoefficient K 15‖ ^ 2
  let c7 := ((1 / 48 : ℝ) - 1 / 288) * a7
  let c9 := ((1 / 80 : ℝ) - 1 / 288) * a9
  let c15 := ((1 / 224 : ℝ) - 1 / 288) * a15
  let upper : ℤ → ℝ := fun m => (1 / 288 : ℝ) * a m +
    (if m = -1 then c7 else 0) + (if m = 1 then c9 else 0) +
      (if m = -2 then c15 else 0)
  have ha := IntegerResidues.class_summable (curvature_sq_summable K hw) 1
  have hu : HasSum upper ((1 / 288 : ℝ) * (∑' m, a m) + c7 + c9 + c15) :=
    (((ha.hasSum.mul_left (1 / 288 : ℝ)).add (hasSum_ite_eq (-1 : ℤ) c7)).add
      (hasSum_ite_eq (1 : ℤ) c9)).add (hasSum_ite_eq (-2 : ℤ) c15)
  have hpoint (m : ℤ) : frequencyWeight K (8 * m + 1) ≤ upper m := by
    by_cases h0 : m = 0
    · subst m
      simp [frequencyWeight, upper, a, curvatureCoefficient, centered_curvature_first_zero K hw]
    · by_cases h7 : m = -1
      · subst m
        norm_num [frequencyWeight, upper, a, c7, a7, curvatureCoefficient_neg, Complex.norm_conj]
        <;> linarith
      · by_cases h9 : m = 1
        · subst m
          norm_num [frequencyWeight, upper, a, c9, a9]
          <;> linarith
        · by_cases h15 : m = -2
          · subst m
            norm_num [frequencyWeight, upper, a, c15, a15,
              curvatureCoefficient_neg, Complex.norm_conj]
            <;> linarith
          · have hm : 8 * m + 1 ≤ (-23 : ℤ) ∨ 17 ≤ 8 * m + 1 := by omega
            have hd : 288 ≤ ((8 * m + 1 : ℤ) : ℝ) ^ 2 - 1 := by
              rcases hm with hm | hm
              · have h : ((8 * m + 1 : ℤ) : ℝ) ≤ -23 := by exact_mod_cast hm
                nlinarith
              · have h : (17 : ℝ) ≤ ((8 * m + 1 : ℤ) : ℝ) := by exact_mod_cast hm
                nlinarith
            simp only [upper, if_neg h7, if_neg h9, if_neg h15, add_zero]
            unfold frequencyWeight
            apply (div_le_iff₀ (by linarith [hd])).mpr
            have h := mul_nonneg (sq_nonneg ‖curvatureCoefficient K (8 * m + 1)‖)
              (show 0 ≤ ((8 * m + 1 : ℤ) : ℝ) ^ 2 - 1 - 288 by linarith)
            dsimp [a]
            nlinarith
  have hsum := Summable.tsum_le_tsum hpoint
    (IntegerResidues.class_summable (frequencyWeight_summable K hw) 1) hu.summable
  rw [hu.tsum_eq] at hsum
  unfold invisibleWeight invisibleEnergy seventhEnergy ninthEnergy fifteenthEnergy
  dsimp [c7, c9, c15, a, a7, a9, a15] at hsum ⊢
  nlinarith

theorem area_three_modes (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    areaDeficit K 1 ≤ Real.pi * invisibleEnergy K / 576 +
      5 * Real.pi * seventhEnergy K / 576 + 13 * Real.pi * ninthEnergy K / 2880 +
      Real.pi * fifteenthEnergy K / 2016 + (Real.pi * isoscelesAmplitude K / 4) *
        Real.sqrt ((2 - Real.sqrt 2) * (1 / 2 - invisibleEnergy K)) := by
  rw [area_deficit_split K hw]
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (invisibleWeight_three_modes K hw) (visibleWeight_le K hw))
    (show 0 ≤ Real.pi / 2 by positivity)
  nlinarith

theorem low_energy_envelope (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hG : isoscelesAmplitude K ≤ MiddleBalance.threshold) :
    Real.pi * invisibleEnergy K / 576 + (Real.pi * isoscelesAmplitude K / 4) *
        Real.sqrt ((2 - Real.sqrt 2) * (1 / 2 - invisibleEnergy K)) ≤
      Real.pi * (2 + Real.sqrt 2) / 4608 + MiddleBalance.eta * isoscelesAmplitude K := by
  have hG0 := (isoscelesAmplitude_bounds K hw).1
  have hE := invisibleEnergy_le K hw
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  have hGscale : Real.sqrt 2 * isoscelesAmplitude K ≤ (1 / 144 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hG hs0
    dsimp [MiddleBalance.threshold] at h
    nlinarith only [h, hs]
  have hroot := mul_le_mul_of_nonneg_left (sqrt_energy_tangent hE)
    (show 0 ≤ Real.pi * isoscelesAmplitude K / 4 by positivity)
  have hrem := mul_nonneg (sub_nonneg.mpr hE)
    (show 0 ≤ (1 / 576 : ℝ) - Real.sqrt 2 * isoscelesAmplitude K / 4 by linarith)
  have hremπ := mul_nonneg Real.pi_pos.le hrem
  unfold MiddleBalance.eta invisibleCap at hE hroot hremπ ⊢
  nlinarith

theorem high_energy_envelope (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    Real.pi * invisibleEnergy K / 576 + (Real.pi * isoscelesAmplitude K / 4) *
        Real.sqrt ((2 - Real.sqrt 2) * (1 / 2 - invisibleEnergy K)) ≤
      Real.pi / 1152 + MiddleBalance.highWeight * isoscelesAmplitude K ^ 2 := by
  let d : ℝ := 2 - Real.sqrt 2
  let y : ℝ := Real.sqrt (d * (1 / 2 - invisibleEnergy K))
  have hd : 0 < d := by
    dsimp [d]
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hrem : 0 ≤ (1 / 2 : ℝ) - invisibleEnergy K := by
    linarith [energy_split_le K hw, visibleEnergy_nonneg K]
  have hy : y ^ 2 = d * (1 / 2 - invisibleEnergy K) := Real.sq_sqrt (mul_nonneg hd.le hrem)
  have hsq := mul_nonneg Real.pi_pos.le (sq_nonneg (y - 72 * d * isoscelesAmplitude K))
  have hb : Real.pi * invisibleEnergy K / 576 +
      (Real.pi * isoscelesAmplitude K / 4) * y ≤
      Real.pi / 1152 + 9 * Real.pi * d * isoscelesAmplitude K ^ 2 := by
    apply (mul_le_mul_left hd).mp
    have hid : Real.pi * (y - 72 * d * isoscelesAmplitude K) ^ 2 =
        576 * (d * (Real.pi / 1152 + 9 * Real.pi * d * isoscelesAmplitude K ^ 2) -
          d * (Real.pi * invisibleEnergy K / 576 +
            (Real.pi * isoscelesAmplitude K / 4) * y)) := by
      nlinarith [congrArg (fun q : ℝ => Real.pi * q) hy]
    rw [hid] at hsq
    linarith
  exact hb

theorem positive_epsilon_eq (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    PositiveMoments.epsilon (PositiveMoments.curvatureWeight K) = ActualRecovery.seventhDefect K := by
  rw [PositiveMoments.curvatureWeight_epsilon K hw, ActualRecovery.seventhDefect_eq K hw]
  simp only [PositiveMoments.curvatureHarmonic, Complex.mul_re,
    Complex.ofNat_re, Complex.ofNat_im, zero_mul, sub_zero]

theorem harmonic_norm (K : ConvexBody) (n : ℤ) :
    ‖PositiveMoments.curvatureHarmonic K n‖ = 2 * ‖curvatureComplexCoefficient K 1 n‖ := by
  simp [PositiveMoments.curvatureHarmonic, norm_mul]

/-- The affine minimum cap is an actual-body bound; only the allowance
`g` being at least the actual sampled spread is an explicit parameter. -/
theorem ninth_cap (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z g : ℝ} (hz : RootSpecification z) (hg : ActualRecovery.spread K z ≤ g) :
    2 * ‖curvatureComplexCoefficient K 1 9‖ ≤
      MiddleBalance.cap (ActualRecovery.seventhDefect K) g (isoscelesAmplitude K) := by
  have he := ActualRecovery.seventhDefect_nonneg K hw
  obtain ⟨hr3, hr5, hr9, hr11⟩ := ActualRecovery.actual_four_recovery_bounds K hw hz
  obtain ⟨hv3, hv5, hv11⟩ := VisibleCoefficients.actual_visible_three_five_eleven K hw
  have hgram := PositiveMoments.actual_curvature_ninth_constraint K hw
  rw [positive_epsilon_eq K hw] at hgram
  simp only [harmonic_norm] at hgram
  have h3 : 2 * ‖curvatureComplexCoefficient K 1 3‖ ≤
      ActualRecovery.seventhDefect K / 20 + 13 * g := by linarith
  have h5 : 2 * ‖curvatureComplexCoefficient K 1 5‖ ≤
      3 * ActualRecovery.seventhDefect K / 25 + 31 * g := by linarith
  have h₁ : 2 * ‖curvatureComplexCoefficient K 1 9‖ ≤
      (6 / 5) * ActualRecovery.seventhDefect K + 300 * g := by linarith
  have h₂ := Analytic.ninth_mixed_cap he (by positivity) (by positivity) hgram h3 h5 hv11
  have h₃ := Analytic.ninth_visible_cap he (by positivity) (by positivity) hgram hv3 hv5 hv11
  unfold MiddleBalance.cap
  apply Analytic.min_three_caps
  · simpa [IntervalCertificate.capValue] using h₁
  · simpa [IntervalCertificate.capValue, VisibleCoefficients.visibleConstant] using h₂
  · simpa [IntervalCertificate.capValue, VisibleCoefficients.visibleConstant] using h₃

theorem aligned_seventh_energy (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    seventhEnergy K = (2 / Real.pi - ActualRecovery.seventhDefect K) ^ 2 := by
  have he := ActualRecovery.seventhDefect_eq K hw
  rw [hphase] at he
  simp only [Complex.neg_re, Complex.ofReal_re] at he
  unfold seventhEnergy curvatureCoefficient
  change 4 * ‖curvatureComplexCoefficient K 1 7‖ ^ 2 = _
  rw [he]
  ring

/-- The selected middle envelope, evaluated on actual body invariants.
The fifteenth alias bound is supplied by the positive-moment recurrence. -/
theorem selected_envelope (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z g : ℝ} (hz : RootSpecification z) (hg : ActualRecovery.spread K z ≤ g)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (h15 : 2 * ‖curvatureComplexCoefficient K 1 15‖ ≤ 2 * ActualRecovery.seventhDefect K) :
    areaDeficit K 1 ≤ MiddleBalance.selectedEnvelope (ActualRecovery.seventhDefect K)
      g (isoscelesAmplitude K) := by
  have hbase := area_three_modes K hw
  rw [aligned_seventh_energy K hw hphase] at hbase
  have h9 := Analytic.square_monotone (by positivity) (ninth_cap K hw hz hg)
  have h15sq := Analytic.square_monotone (by positivity) h15
  have h9w := mul_le_mul_of_nonneg_left h9
    (show 0 ≤ 13 * Real.pi / 2880 by positivity)
  have h15w := mul_le_mul_of_nonneg_left h15sq
    (show 0 ≤ Real.pi / 2016 by positivity)
  have he9 : ninthEnergy K = (2 * ‖curvatureComplexCoefficient K 1 9‖) ^ 2 := by
    unfold ninthEnergy curvatureCoefficient
    change 4 * ‖curvatureComplexCoefficient K 1 9‖ ^ 2 = _
    ring
  have he15 : fifteenthEnergy K = (2 * ‖curvatureComplexCoefficient K 1 15‖) ^ 2 := by
    unfold fifteenthEnergy curvatureCoefficient
    change 4 * ‖curvatureComplexCoefficient K 1 15‖ ^ 2 = _
    ring
  rw [he9, he15] at hbase
  unfold MiddleBalance.selectedEnvelope
  split_ifs with hG
  · have henv := low_energy_envelope K hw hG
    dsimp [MiddleBalance.envelope, MiddleBalance.qWeight]
    nlinarith
  · have henv := high_energy_envelope K hw
    dsimp [MiddleBalance.envelope, MiddleBalance.qWeight]
    nlinarith

end Linderholm.MiddleSpectral
