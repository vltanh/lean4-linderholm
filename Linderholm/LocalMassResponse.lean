module

public import Linderholm.LocalResponseKernels
public import Linderholm.SwitchQuadrature

@[expose] public section

/-!
# Actual third and fifth switch-mass recovery

Both reflected sample families enter one common spread. Their two response
errors are bounded by the actual switch moment. Exact switch multipliers
then give the constants 1.3, 8, 2.8, 27 and the finite-inversion mass bound.
-/

noncomputable section

namespace Linderholm.LocalResponse

open Set MeasureTheory
open scoped BigOperators
open BlochGreen BlochResidualIdentification ResidualRecovery
open Certificate RealFourier SevenPointConvolution SwitchPrimitive

theorem responseLip_nonneg (j : Fin 2) : 0 ≤ (responseLip j : ℝ) := by
  fin_cases j <;> norm_num [responseLip, greenIndex, SwitchPotential.derivativeBound]

theorem projected_lipschitz (j : Fin 2) (t α : ℝ) :
    LipschitzWith (Real.toNNReal (responseLip j : ℝ))
      (projectedTriangle (residualHarmonic (residualIndex j))
        (residual_gap_pos (residualIndex j)).ne' t α) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [Real.toNNReal_of_nonneg (responseLip_nonneg j), Real.norm_eq_abs]
  exact projected_difference_le j t α x y

theorem normalized_quadrature_error (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (j : Fin 2) (t α : ℝ) :
    ‖(1 / Real.pi : ℂ) * SwitchQuadrature.error K
      (projectedTriangle (residualHarmonic (residualIndex j))
        (residual_gap_pos (residualIndex j)).ne' t α)‖ ≤
      (responseLip j : ℝ) * localMoment K / Real.pi := by
  have h := SwitchQuadrature.error_bound K hw (projected_lipschitz j t α)
  rw [Real.toNNReal_of_nonneg (responseLip_nonneg j)] at h
  simp only [NNReal.coe_mk] at h
  rw [norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / Real.pi by positivity)
  convert hs using 1 <;> ring

theorem projected_response_error (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (j : Fin 2) (t α : ℝ) :
    ‖sampleCoefficient (residualSampleIndex (residualIndex j))
        (fun q => SupportModel.numeratorOscillation (angularSupport K)
          (t + sampleShift q) α) -
      (projectedTriangle (residualHarmonic (residualIndex j))
          (residual_gap_pos (residualIndex j)).ne' t α heptagonL *
        ResidualTrig.phase ((residualHarmonic (residualIndex j) : ℝ) * heptagonL)) *
      SwitchMass.coefficient (SwitchMass.bodyMasses K)
        (residualHarmonic (residualIndex j) : ℤ)‖ ≤
      (responseLip j : ℝ) * localMoment K / Real.pi := by
  have h := normalized_quadrature_error K hw j t α
  unfold SwitchQuadrature.error SwitchQuadrature.atomSum at h
  rw [mul_sub, projected_deviation_integral K hw,
    projected_atomic_sum K hw] at h
  have hs := residual_triangle_projection K hw (residualIndex j) t α
  rw [← hs] at h
  exact h

theorem paired_sample_norm_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (z : ℝ) (h : Fin 4) :
    ‖sampleCoefficient (residualSampleIndex h) (ActualRecovery.plusNumeratorSamples K z)‖ +
      ‖sampleCoefficient (residualSampleIndex h) (ActualRecovery.minusNumeratorSamples K z)‖ ≤
      4 * ActualRecovery.spread K z := by
  have hp := sampleCoefficient_norm_le (residualSampleIndex h)
    (ActualRecovery.plusSamples K z) (ActualRecovery.globalMaximum K z)
    (ActualRecovery.plusSamples_le K hw z)
  have hm := sampleCoefficient_norm_le (residualSampleIndex h)
    (ActualRecovery.minusSamples K z) (ActualRecovery.globalMaximum K z)
    (ActualRecovery.minusSamples_le K hw z)
  unfold ActualRecovery.plusSamples at hp
  unfold ActualRecovery.minusSamples at hm
  rw [ActualRecovery.sampleCoefficient_neg, norm_neg] at hp hm
  unfold ActualRecovery.spread globalSpread ActualRecovery.plusSamples ActualRecovery.minusSamples
  linarith

theorem multiplier_times_mass_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (z : ℝ) (j : Fin 2) :
    ‖actualProjected z (residualIndex j) heptagonL‖ *
      SwitchMass.amplitude (SwitchMass.bodyMasses K) (residualHarmonic (residualIndex j) : ℤ) ≤
      2 * ActualRecovery.spread K z + (responseLip j : ℝ) * localMoment K / Real.pi := by
  have hp := projected_response_error K hw j (HeptagonRight.orientation z) (heptagonAlpha z)
  have hm := projected_response_error K hw j (heptagonL - HeptagonRight.orientation z)
    (Real.pi / 2 - heptagonAlpha z)
  change ‖sampleCoefficient (residualSampleIndex (residualIndex j))
      (ActualRecovery.plusNumeratorSamples K z) - multiplierPlus z (residualIndex j) *
      SwitchMass.coefficient (SwitchMass.bodyMasses K)
        (residualHarmonic (residualIndex j) : ℤ)‖ ≤ _ at hp
  change ‖sampleCoefficient (residualSampleIndex (residualIndex j))
      (ActualRecovery.minusNumeratorSamples K z) - multiplierMinus z (residualIndex j) *
      SwitchMass.coefficient (SwitchMass.bodyMasses K)
        (residualHarmonic (residualIndex j) : ℤ)‖ ≤ _ at hm
  have hbound {a b : ℂ} {C : ℝ} (h : ‖a - b‖ ≤ C) : ‖b‖ ≤ ‖a‖ + C := by
    have hn := norm_add_le a (b - a)
    have he : a + (b - a) = b := by ring
    rw [he, norm_sub_rev] at hn
    linarith
  have hp' := hbound hp
  have hm' := hbound hm
  rw [norm_mul, (multipliers_norm z (residualIndex j)).1] at hp'
  rw [norm_mul, (multipliers_norm z (residualIndex j)).2] at hm'
  have hs := paired_sample_norm_bound K hw z (residualIndex j)
  unfold SwitchMass.amplitude
  linarith

theorem response_ratio (j : Fin 2) :
    (responseLip j : ℝ) / Real.pi ≤ (![13 / 40, 21 / 100] : Fin 2 → ℝ) j := by
  apply (div_le_iff₀ Real.pi_pos).2
  have hπ := Real.pi_gt_d6
  fin_cases j <;> norm_num [responseLip, greenIndex, SwitchPotential.derivativeBound] <;> linarith

/-- The actual atomic amplitudes, with the sharper common-spread constants. -/
theorem actual_third_fifth_mass_bounds (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) {z : ℝ} (hz : RootSpecification z) :
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 3 ≤
      (13 / 10 : ℝ) * localMoment K + 8 * ActualRecovery.spread K z ∧
    SwitchMass.amplitude (SwitchMass.bodyMasses K) 5 ≤
      (14 / 5 : ℝ) * localMoment K + 27 * ActualRecovery.spread K z := by
  have hT := localMoment_nonneg K hw
  have hg := ActualRecovery.spread_nonneg K hw z
  have hbound (j : Fin 2) := multiplier_times_mass_le K hw z j
  have hlower (j : Fin 2) := mul_le_mul_of_nonneg_right (actual_switch_lower hz j)
    (SwitchMass.amplitude_nonneg (SwitchMass.bodyMasses K)
      (residualHarmonic (residualIndex j) : ℤ))
  have hratio (j : Fin 2) := mul_le_mul_of_nonneg_right (response_ratio j) hT
  have h0 := hbound 0
  have h1 := hbound 1
  have hl0 := hlower 0
  have hl1 := hlower 1
  have hr0 := hratio 0
  have hr1 := hratio 1
  norm_num [residualIndex, residualHarmonic, switchLower] at h0 h1 hl0 hl1 hr0 hr1
  have hscale (r : ℝ) : r * localMoment K / Real.pi = r / Real.pi * localMoment K := by ring
  rw [hscale] at h0 h1
  exact ⟨by linarith only [h0, hl0, hr0], by linarith only [h1, hl1, hr1, hg]⟩

theorem actual_max_mass_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z)
    (hphase : curvatureComplexCoefficient K 1 7 =
      -(‖curvatureComplexCoefficient K 1 7‖ : ℂ)) :
    maxMass K ≤ (88 / 35 : ℝ) * localMoment K +
      (110 / 7 : ℝ) * ActualRecovery.spread K z := by
  have h1 := actual_first_mass_bound K hw
  have h7 := actual_seventh_mass_bound K hw hphase
  obtain ⟨h3, h5⟩ := actual_third_fifth_mass_bounds K hw hz
  have hT := localMoment_nonneg K hw
  have hg := ActualRecovery.spread_nonneg K hw z
  have hπ : Real.pi < 22 / 7 := by linarith [Real.pi_lt_d6]
  have hcoef : (Real.pi / 7) *
      (SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 +
       SwitchMass.amplitude (SwitchMass.bodyMasses K) 3 +
       SwitchMass.amplitude (SwitchMass.bodyMasses K) 5 +
       SwitchMass.amplitude (SwitchMass.bodyMasses K) 7 / 2) ≤
      (88 / 35 : ℝ) * localMoment K + (110 / 7 : ℝ) * ActualRecovery.spread K z := by
    have hs := mul_le_mul_of_nonneg_left
      (show SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 +
          SwitchMass.amplitude (SwitchMass.bodyMasses K) 3 +
          SwitchMass.amplitude (SwitchMass.bodyMasses K) 5 +
          SwitchMass.amplitude (SwitchMass.bodyMasses K) 7 / 2 ≤
          localMoment K / Real.pi + (13 / 10 : ℝ) * localMoment K +
            8 * ActualRecovery.spread K z + (14 / 5 : ℝ) * localMoment K +
            27 * ActualRecovery.spread K z + (7 * localMoment K / Real.pi) / 2 by linarith)
      (show 0 ≤ Real.pi / 7 by positivity)
    have he : (Real.pi / 7) *
        (localMoment K / Real.pi + (13 / 10 : ℝ) * localMoment K +
          8 * ActualRecovery.spread K z + (14 / 5 : ℝ) * localMoment K +
          27 * ActualRecovery.spread K z + (7 * localMoment K / Real.pi) / 2) =
        (9 / 14 + (41 / 70) * Real.pi) * localMoment K +
          5 * Real.pi * ActualRecovery.spread K z := by
      field_simp [Real.pi_ne_zero]
      <;> ring
    rw [he] at hs
    have hTπ := mul_le_mul_of_nonneg_right hπ.le hT
    have hgπ := mul_le_mul_of_nonneg_right hπ.le hg
    nlinarith
  unfold maxMass
  apply Finset.sup'_le
  intro j _
  exact (SwitchMass.mass_abs_le_amplitudes (SwitchMass.bodyMasses K) j).trans hcoef

end Linderholm.LocalResponse
