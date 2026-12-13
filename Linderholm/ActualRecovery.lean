module

public import Linderholm.BlochResidualIdentification
public import Linderholm.SevenPointConvolution
public import Linderholm.PositiveMomentIdentification
public import Linderholm.AspectComparison

@[expose] public section

/-!
# Recovery from the actual fourteen support samples

The reference step function is used only as an explicit Fourier reference.
Its orthogonality to every residual class is proved by translation.  The
weighted distance to it is the actual seventh defect.  Combining the true
kernel bound and the actual support convolution yields the four recovery
inequalities for arbitrary width-one convex bodies.

No sampled maximum or curvature coefficient is an abstract input to the
final sampled-spread theorem.  Source draft only; not compiled.
-/

noncomputable section

namespace Linderholm.ActualRecovery

open Set MeasureTheory
open scoped BigOperators
open BlochGreen BlochResidualIdentification ResidualRecovery Certificate
open RealFourier SevenPointConvolution
open ResidualTrig (phase)
open ResidualCoefficients (mixImag)

def referenceStep (θ : ℝ) : ℝ := if 0 ≤ Real.cos (7 * θ) then -1 / 2 else 1 / 2

theorem referenceStep_measurable : Measurable referenceStep := by
  unfold referenceStep
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    measurable_const measurable_const

theorem referenceStep_abs (θ : ℝ) : |referenceStep θ| = (1 / 2 : ℝ) := by
  unfold referenceStep
  split_ifs <;> norm_num

theorem referenceStep_periodic : Function.Periodic referenceStep (2 * heptagonP) := by
  intro θ
  have he : 7 * (θ + 2 * heptagonP) = 7 * θ + 2 * Real.pi := by
    unfold heptagonP
    ring
  simp only [referenceStep, he, Real.cos_add_two_pi]

theorem referenceStep_full_periodic : Function.Periodic referenceStep (2 * Real.pi) := by
  have h := referenceStep_periodic.nat_mul 7
  have he : ((7 : ℕ) : ℝ) * (2 * heptagonP) = 2 * Real.pi := by unfold heptagonP; norm_num; ring
  simpa only [he] using h

def deviation (K : ConvexBody) (θ : ℝ) : ℝ := centeredCurvature K 1 θ - referenceStep θ

theorem deviation_measurable (K : ConvexBody) : Measurable (deviation K) :=
  (centeredCurvature_measurable K 1).sub referenceStep_measurable

theorem deviation_abs_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (θ : ℝ) :
    |deviation K θ| ≤ 1 := by
  have h := (abs_sub (centeredCurvature K 1 θ) (referenceStep θ)).trans
    (add_le_add (centeredCurvature_abs_le K hw θ) (referenceStep_abs θ).le)
  norm_num at h
  exact h

theorem weighted_deviation_identity (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (θ : ℝ) :
    |deviation K θ| * |Real.cos (7 * θ)| =
      centeredCurvature K 1 θ * Real.cos (7 * θ) + |Real.cos (7 * θ)| / 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (centeredCurvature_abs_le K hw θ)
  by_cases hc : 0 ≤ Real.cos (7 * θ)
  · have hr : 0 ≤ centeredCurvature K 1 θ - (-1 / 2 : ℝ) := by linarith
    simp only [deviation, referenceStep, if_pos hc, abs_of_nonneg hc, abs_of_nonneg hr]
    ring
  · have hr : centeredCurvature K 1 θ - (1 / 2 : ℝ) ≤ 0 := by linarith
    simp only [deviation, referenceStep, if_neg hc, abs_of_nonpos hr,
      abs_of_neg (lt_of_not_ge hc)]
    ring

def seventhDefect (K : ConvexBody) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, |deviation K θ| * |Real.cos (7 * θ)|) / Real.pi

theorem weighted_deviation_intervalIntegrable (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    IntervalIntegrable (fun θ => |deviation K θ| * |Real.cos (7 * θ)|)
      volume 0 (2 * Real.pi) := by
  apply bounded_intervalIntegrable (C := 1)
    ((deviation_measurable K).abs.mul (by fun_prop))
  intro θ
  change abs (abs (deviation K θ) * abs (Real.cos (7 * θ))) ≤ 1
  rw [abs_mul, abs_abs, abs_abs]
  exact (mul_le_mul (deviation_abs_le K hw θ) (Real.abs_cos_le_one _)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem seventhDefect_nonneg (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    0 ≤ seventhDefect K := by
  apply div_nonneg _ Real.pi_pos.le
  exact intervalIntegral.integral_nonneg (by positivity)
    (fun θ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem seventhDefect_eq (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    seventhDefect K = 2 / Real.pi + 2 * (curvatureComplexCoefficient K 1 7).re := by
  have hi₁ : IntervalIntegrable
      (fun θ => centeredCurvature K 1 θ * Real.cos (7 * θ)) volume 0 (2 * Real.pi) := by
    exact (bounded_intervalIntegrable (centeredCurvature_measurable K 1)
      (centeredCurvature_abs_le K hw) 0 (2 * Real.pi)).mul_continuousOn (by fun_prop)
  have hi₂ : IntervalIntegrable
      (fun θ : ℝ => |Real.cos (7 * θ)| / 2) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hc := congrArg Complex.re (complexCoefficient_nat
    (centeredCurvature_measurable K 1) (centeredCurvature_abs_le K hw) 7)
  change (curvatureComplexCoefficient K 1 7).re = _ at hc
  norm_num [Complex.div_re, Complex.div_im] at hc
  unfold seventhDefect
  simp_rw [weighted_deviation_identity K hw]
  rw [intervalIntegral.integral_add hi₁ hi₂]
  have he : (∫ θ in (0 : ℝ)..2 * Real.pi, |Real.cos (7 * θ)| / 2) = 2 := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const,
      PositiveMoments.integral_abs_cos_seven]
    norm_num
  rw [he]
  rw [add_div]
  unfold cosCoefficient cosWave at hc
  norm_num only [Nat.cast_ofNat] at hc
  linarith

theorem globalResidual_shift (z : ℝ) (h : Fin 4) (θ : ℝ) (j : ℤ) :
    globalResidual z h (θ + (j : ℝ) * heptagonP) =
      phase (-((residualHarmonic h : ℝ) * (j : ℝ) * heptagonP)) * globalResidual z h θ := by
  unfold globalResidual
  rw [show θ + (j : ℝ) * heptagonP - heptagonL =
      (θ - heptagonL) + (j : ℝ) * heptagonP by ring,
    actualMixedResidual_shift]
  ring

theorem globalResidual_periodic (z : ℝ) (h : Fin 4) :
    Function.Periodic (globalResidual z h) (2 * Real.pi) := by
  intro θ
  have hg := globalResidual_shift z h θ 14
  have hp : (14 : ℤ) * heptagonP = 2 * Real.pi := by norm_num; unfold heptagonP; ring
  have he : -((residualHarmonic h : ℝ) * (14 : ℤ) * heptagonP) =
      ((-(residualHarmonic h : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    unfold heptagonP
    ring
  rw [hp, he, phase_int_period, one_mul] at hg
  exact hg

theorem residual_short_phase_ne_one (h : Fin 4) :
    phase (-((residualHarmonic h : ℝ) * 2 * heptagonP)) ≠ 1 := by
  have he : phase (-((residualHarmonic h : ℝ) * 2 * heptagonP)) =
      SevenPointConvolution.root (-(residualHarmonic h : ℤ)) := by
    unfold SevenPointConvolution.root heptagonP
    congr 1
    push_cast
    ring
  rw [he, residual_root]
  exact sampleRoot_ne_one _

/-- The reference step has no contribution in a non-seventh alias class.
This uses its exact short period and the true Bloch multiplier. -/
theorem reference_residual_integral_zero (z : ℝ) (h : Fin 4) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (referenceStep θ : ℂ) * globalResidual z h θ) = 0 := by
  have hp : Function.Periodic
      (fun θ => (referenceStep θ : ℂ) * globalResidual z h θ) (2 * Real.pi) := by
    intro θ
    change (referenceStep (θ + 2 * Real.pi) : ℂ) * globalResidual z h (θ + 2 * Real.pi) =
      (referenceStep θ : ℂ) * globalResidual z h θ
    rw [referenceStep_full_periodic θ, globalResidual_periodic z h θ]
  have he (θ : ℝ) : (referenceStep (θ + 2 * heptagonP) : ℂ) *
      globalResidual z h (θ + 2 * heptagonP) =
      phase (-((residualHarmonic h : ℝ) * 2 * heptagonP)) *
        ((referenceStep θ : ℂ) * globalResidual z h θ) := by
    have hg := globalResidual_shift z h θ 2
    norm_num only [Int.cast_ofNat] at hg
    rw [referenceStep_periodic θ, hg]
    ring
  have hshift := periodic_integral_shift hp (2 * heptagonP)
  simp_rw [he] at hshift
  rw [intervalIntegral.integral_const_mul] at hshift
  have hz : (phase (-((residualHarmonic h : ℝ) * 2 * heptagonP)) - 1) *
      (∫ θ in (0 : ℝ)..2 * Real.pi, (referenceStep θ : ℂ) * globalResidual z h θ) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (residual_short_phase_ne_one h))

theorem globalResidual_continuous (z : ℝ) (h : Fin 4) : Continuous (globalResidual z h) := by
  have hc : Continuous (actualProjected z h) :=
    SevenPointConvolution.projectedTriangle_continuous _ _ _ _
  unfold globalResidual actualMixedResidual
  have hp := BlochGreen.phase_continuous
  fun_prop

theorem density_residual_intervalIntegrable {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ θ, |f θ| ≤ C) (z : ℝ) (h : Fin 4) :
    IntervalIntegrable (fun θ => (f θ : ℂ) * globalResidual z h θ)
      volume 0 (2 * Real.pi) := by
  have hi : IntervalIntegrable (fun θ => (f θ : ℂ)) volume 0 (2 * Real.pi) := by
    apply complexBounded_intervalIntegrable (Complex.continuous_ofReal.measurable.comp hf)
    intro θ
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb θ
  exact hi.mul_continuousOn (globalResidual_continuous z h).continuousOn

theorem deviation_residual_integral (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (z : ℝ) (h : Fin 4) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (deviation K θ : ℂ) * globalResidual z h θ) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, (centeredCurvature K 1 θ : ℂ) * globalResidual z h θ := by
  simp only [deviation, Complex.ofReal_sub, sub_mul]
  rw [intervalIntegral.integral_sub
    (density_residual_intervalIntegrable (centeredCurvature_measurable K 1)
      (centeredCurvature_abs_le K hw) z h)
    (density_residual_intervalIntegrable referenceStep_measurable
      (fun θ => (referenceStep_abs θ).le) z h),
    reference_residual_integral_zero, sub_zero]

/-- The integrated error for actual curvature, with the sharp printed
residual constants and without any smallness or regularity hypothesis. -/
theorem actual_integrated_residual_bound (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) {z : ℝ} (hz : RootSpecification z) (h : Fin 4) :
    ‖(1 / Real.pi : ℂ) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (centeredCurvature K 1 θ : ℂ) * globalResidual z h θ‖ ≤
      (residualAmplitude h : ℝ) * seventhDefect K := by
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hi : Integrable (fun θ => |deviation K θ| * |Real.cos (7 * θ)|)
      (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    (weighted_deviation_intervalIntegrable K hw).1
  have hb := weighted_integral_norm_le (volume.restrict (Ioc 0 (2 * Real.pi)))
    (deviation K) (fun θ => |Real.cos (7 * θ)|) (globalResidual z h)
    (residualAmplitude h : ℝ) hi
    (Filter.Eventually.of_forall (globalResidual_bound hz h))
  rw [← intervalIntegral.integral_of_le hpos,
    ← intervalIntegral.integral_of_le hpos, deviation_residual_integral K hw] at hb
  rw [norm_mul]
  have hn : ‖(1 / Real.pi : ℂ)‖ = 1 / Real.pi := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hn]
  have hm := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 / Real.pi by positivity)
  simpa only [seventhDefect, div_eq_mul_inv, one_mul, mul_assoc, mul_left_comm, mul_comm] using hm

/-! ## Actual support arrays and global spread -/

def plusNumeratorSamples (K : ConvexBody) (z : ℝ) (j : Fin 7) : ℝ :=
  SupportModel.numeratorOscillation (angularSupport K)
    (HeptagonRight.orientation z + sampleShift j) (heptagonAlpha z)

def minusNumeratorSamples (K : ConvexBody) (z : ℝ) (j : Fin 7) : ℝ :=
  SupportModel.numeratorOscillation (angularSupport K)
    ((heptagonL - HeptagonRight.orientation z) + sampleShift j)
      (Real.pi / 2 - heptagonAlpha z)

def plusSamples (K : ConvexBody) (z : ℝ) (j : Fin 7) : ℝ := -plusNumeratorSamples K z j
def minusSamples (K : ConvexBody) (z : ℝ) (j : Fin 7) : ℝ := -minusNumeratorSamples K z j

def globalMaximum (K : ConvexBody) (z : ℝ) : ℝ :=
  AspectComparison.reflectedAmplitude K (heptagonAlpha z)

/-- This is the full-family maximum minus the mean of all fourteen actual
samples, not a separate maximum chosen for each seven-point family. -/
def spread (K : ConvexBody) (z : ℝ) : ℝ :=
  globalSpread (globalMaximum K z) (plusSamples K z) (minusSamples K z)

theorem plusSamples_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (z : ℝ) (j : Fin 7) : plusSamples K z j ≤ globalMaximum K z := by
  have h := (AspectComparison.amplitude_spec K hw (heptagonAlpha z)).1
    (HeptagonRight.orientation z + sampleShift j)
  exact (neg_le_abs _).trans (h.trans (le_max_left _ _))

theorem minusSamples_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (z : ℝ) (j : Fin 7) : minusSamples K z j ≤ globalMaximum K z := by
  have h := (AspectComparison.amplitude_spec K hw (Real.pi / 2 - heptagonAlpha z)).1
    ((heptagonL - HeptagonRight.orientation z) + sampleShift j)
  exact (neg_le_abs _).trans (h.trans (le_max_right _ _))

theorem spread_nonneg (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (z : ℝ) :
    0 ≤ spread K z := globalSpread_nonneg (plusSamples_le K hw z) (minusSamples_le K hw z)

theorem sampleCoefficient_neg (k : Fin 6) (g : Fin 7 → ℝ) :
    sampleCoefficient k (fun j => -g j) = -sampleCoefficient k g := by
  simp only [sampleCoefficient, Complex.ofReal_neg, neg_mul,
    Finset.sum_neg_distrib, mul_neg]

theorem phase_coefficient (K : ConvexBody) (n : ℕ) :
    (1 / Real.pi : ℂ) * (∫ θ in (0 : ℝ)..2 * Real.pi,
      (centeredCurvature K 1 θ : ℂ) * phase (-((n : ℝ) * θ))) =
      2 * curvatureComplexCoefficient K 1 (n : ℤ) := by
  change _ = 2 * complexCoefficient (centeredCurvature K 1) (n : ℤ)
  rw [complexCoefficient_integral]
  have he : (fun θ : ℝ => (centeredCurvature K 1 θ : ℂ) * phase (-((n : ℝ) * θ))) =
      fun θ => kernel (n : ℤ) θ * (centeredCurvature K 1 θ : ℂ) := by
    funext θ
    rw [BlochGreen.phase_eq_exp]
    simp only [kernel, Int.cast_natCast, neg_mul]
    ring
  rw [he]
  simp only [Complex.real_smul]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp] <;> ring

theorem curvature_phase_intervalIntegrable (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℕ) :
    IntervalIntegrable (fun θ => (centeredCurvature K 1 θ : ℂ) *
      phase (-((n : ℝ) * θ))) volume 0 (2 * Real.pi) := by
  have hr : IntervalIntegrable (fun θ => (centeredCurvature K 1 θ : ℂ))
      volume 0 (2 * Real.pi) := by
    apply complexBounded_intervalIntegrable (complexCenteredCurvature_measurable K 1)
    intro θ
    simpa only [complexCenteredCurvature, Complex.norm_real, Real.norm_eq_abs] using
      centeredCurvature_abs_le K hw θ
  exact hr.mul_continuousOn (BlochGreen.phase_continuous.comp (by fun_prop)).continuousOn

def correction (K : ConvexBody) (z : ℝ) (h : Fin 4) : ℂ :=
  mix h * sampleCoefficient (residualSampleIndex h) (plusNumeratorSamples K z) / multiplierPlus z h +
    (1 - mix h) * sampleCoefficient (residualSampleIndex h) (minusNumeratorSamples K z) /
      multiplierMinus z h

/-- The residual integral is identified with actual coefficients and actual
support samples; this is the missing convolution-to-recovery bridge. -/
theorem integrated_residual_formula (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) {z : ℝ} (hz : RootSpecification z) (h : Fin 4) :
    (1 / Real.pi : ℂ) * (∫ θ in (0 : ℝ)..2 * Real.pi,
      (centeredCurvature K 1 θ : ℂ) * globalResidual z h θ) =
      correction K z h - 2 * curvatureComplexCoefficient K 1 (residualHarmonic h : ℤ) := by
  have hp := residual_triangle_projection K hw h
    (HeptagonRight.orientation z) (heptagonAlpha z)
  change sampleCoefficient (residualSampleIndex h) (plusNumeratorSamples K z) =
    (1 / Real.pi : ℂ) * ∫ θ in (0 : ℝ)..2 * Real.pi,
      (centeredCurvature K 1 θ : ℂ) * actualProjected z h θ at hp
  have hm := residual_triangle_projection K hw h
    (heptagonL - HeptagonRight.orientation z) (Real.pi / 2 - heptagonAlpha z)
  change sampleCoefficient (residualSampleIndex h) (minusNumeratorSamples K z) =
    (1 / Real.pi : ℂ) * ∫ θ in (0 : ℝ)..2 * Real.pi,
      (centeredCurvature K 1 θ : ℂ) * actualReflectedProjected z h θ at hm
  have hi₁ := curvature_projected_intervalIntegrable K hw (residualHarmonic h)
    (residual_gap_pos h).ne' (HeptagonRight.orientation z) (heptagonAlpha z)
  have hi₂ := curvature_projected_intervalIntegrable K hw (residualHarmonic h)
    (residual_gap_pos h).ne' (heptagonL - HeptagonRight.orientation z)
      (Real.pi / 2 - heptagonAlpha z)
  have hi₃ := curvature_phase_intervalIntegrable K hw (residualHarmonic h)
  have he : (fun θ : ℝ => (centeredCurvature K 1 θ : ℂ) * globalResidual z h θ) =
      fun θ => (mix h / multiplierPlus z h) *
          ((centeredCurvature K 1 θ : ℂ) * actualProjected z h θ) +
        ((1 - mix h) / multiplierMinus z h) *
          ((centeredCurvature K 1 θ : ℂ) * actualReflectedProjected z h θ) -
        (centeredCurvature K 1 θ : ℂ) * phase (-((residualHarmonic h : ℝ) * θ)) := by
    funext θ
    rw [globalResidual_formula hz h θ]
    ring
  have hplus : IntervalIntegrable
      (fun θ => (centeredCurvature K 1 θ : ℂ) * actualProjected z h θ)
      volume 0 (2 * Real.pi) := hi₁
  have hminus : IntervalIntegrable
      (fun θ => (centeredCurvature K 1 θ : ℂ) * actualReflectedProjected z h θ)
      volume 0 (2 * Real.pi) := hi₂
  rw [he, intervalIntegral.integral_sub
    ((hplus.const_mul _).add (hminus.const_mul _)) hi₃,
    intervalIntegral.integral_add (hplus.const_mul _) (hminus.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  calc
    _ = mix h * ((1 / Real.pi : ℂ) * ∫ θ in (0 : ℝ)..2 * Real.pi,
          (centeredCurvature K 1 θ : ℂ) * actualProjected z h θ) / multiplierPlus z h +
        (1 - mix h) * ((1 / Real.pi : ℂ) * ∫ θ in (0 : ℝ)..2 * Real.pi,
          (centeredCurvature K 1 θ : ℂ) * actualReflectedProjected z h θ) / multiplierMinus z h -
        (1 / Real.pi : ℂ) * ∫ θ in (0 : ℝ)..2 * Real.pi,
          (centeredCurvature K 1 θ : ℂ) * phase (-((residualHarmonic h : ℝ) * θ)) := by ring
    _ = _ := by rw [← hp, ← hm, phase_coefficient]; rfl

theorem actual_recovery_error (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) {z : ℝ} (hz : RootSpecification z) (h : Fin 4) :
    ‖2 * curvatureComplexCoefficient K 1 (residualHarmonic h : ℤ) - correction K z h‖ ≤
      (residualAmplitude h : ℝ) * seventhDefect K := by
  have hb := actual_integrated_residual_bound K hw hz h
  rw [integrated_residual_formula K hw hz h, norm_sub_rev] at hb
  exact hb

theorem correction_eq_sample_recovery (K : ConvexBody) (z : ℝ) (h : Fin 4) :
    correction K z h =
      mix h * sampleCoefficient (residualSampleIndex h) (plusSamples K z) / (-multiplierPlus z h) +
      (1 - mix h) * sampleCoefficient (residualSampleIndex h) (minusSamples K z) /
        (-multiplierMinus z h) := by
  unfold correction plusSamples minusSamples
  rw [sampleCoefficient_neg, sampleCoefficient_neg]
  ring

/-- All four global recovery inequalities for the actual arbitrary body.
The only inputs are its width and the exact aspect root. -/
theorem actual_recovery (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) {z : ℝ} (hz : RootSpecification z) (h : Fin 4) :
    2 * ‖curvatureComplexCoefficient K 1 (residualHarmonic h : ℤ)‖ ≤
      (residualAmplitude h : ℝ) * seventhDefect K + (spreadConstant h : ℝ) * spread K z := by
  have herr := actual_recovery_error K hw hz h
  rw [correction_eq_sample_recovery] at herr
  have hA : ‖-multiplierPlus z h‖ = ‖-multiplierMinus z h‖ := by
    rw [norm_neg, norm_neg, (multipliers_norm z h).1, (multipliers_norm z h).2]
  have hrec := recovery_from_reflected_arrays (residualSampleIndex h) (residualSampleIndex h)
    (plusSamples K z) (minusSamples K z) (globalMaximum K z) (mixImag h : ℝ)
    (residualAmplitude h : ℝ) (seventhDefect K)
    (2 * curvatureComplexCoefficient K 1 (residualHarmonic h : ℤ))
    (-multiplierPlus z h) (-multiplierMinus z h) hA
    (plusSamples_le K hw z) (minusSamples_le K hw z) herr
  have hfactor := mul_le_mul_of_nonneg_right (actual_spread_multiplier_le hz h)
    (spread_nonneg K hw z)
  change _ ≤ (residualAmplitude h : ℝ) * seventhDefect K +
    (4 * ‖ResidualRecovery.symmetricMix (mixImag h : ℝ)‖ / ‖-multiplierPlus z h‖) *
      spread K z at hrec
  rw [norm_neg, (multipliers_norm z h).1, norm_mul] at hrec
  norm_num at hrec
  exact hrec.trans (add_le_add le_rfl hfactor)

theorem actual_four_recovery_bounds (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) {z : ℝ} (hz : RootSpecification z) :
    2 * ‖curvatureComplexCoefficient K 1 3‖ ≤ seventhDefect K / 20 + 13 * spread K z ∧
    2 * ‖curvatureComplexCoefficient K 1 5‖ ≤ 3 * seventhDefect K / 25 + 31 * spread K z ∧
    2 * ‖curvatureComplexCoefficient K 1 9‖ ≤ 6 * seventhDefect K / 5 + 300 * spread K z ∧
    2 * ‖curvatureComplexCoefficient K 1 11‖ ≤ 11 * seventhDefect K / 10 + 230 * spread K z := by
  have h₀ := actual_recovery K hw hz 0
  have h₁ := actual_recovery K hw hz 1
  have h₂ := actual_recovery K hw hz 2
  have h₃ := actual_recovery K hw hz 3
  norm_num [residualHarmonic, residualAmplitude, spreadConstant] at h₀ h₁ h₂ h₃
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Linderholm.ActualRecovery
