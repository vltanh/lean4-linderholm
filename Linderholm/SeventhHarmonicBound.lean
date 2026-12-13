module

public import Linderholm.JointHarmonicIntegration
public import Linderholm.PositiveMomentIdentification

@[expose] public section

/-!
# The sharp seventh harmonic bound and exact phase alignment

Translation invariance computes the absolute mean of every phased seventh
wave.  Duality then gives the sharp bound 2/pi for the real Fourier
amplitude of the actual curvature.  No choice of phase is left as an input.
-/

noncomputable section

namespace Linderholm.SeventhHarmonicBound

open MeasureTheory AddCircle
open JointHarmonicIntegration

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def phaseShift (z : ℂ) : OctagonalFourier.Circle := ((Complex.arg z / 7 : ℝ) : OctagonalFourier.Circle)

theorem phaseShift_character (z : ℂ) (hz : ‖z‖ = 1) :
    fourier 7 (phaseShift z) = z := by
  rw [phaseShift, PositiveMoments.fourier_real]
  norm_num only [Int.cast_ofNat]
  rw [show (7 : ℝ) * (Complex.arg z / 7) = Complex.arg z by ring]
  have hr := Complex.norm_mul_cos_arg z
  have hi := Complex.norm_mul_sin_arg z
  rw [hz, one_mul] at hr hi
  apply Complex.ext <;> simp [hr, hi]

theorem phased_seventh_abs_mean (z : ℂ) (hz : ‖z‖ = 1) :
    (∫ x : OctagonalFourier.Circle, |(z * fourier 7 x).re| ∂haarAddCircle) = 2 / Real.pi := by
  have he : (fun x : OctagonalFourier.Circle => |(z * fourier 7 x).re|) =
      fun x => |PositiveMoments.realCharacter 7 (x + phaseShift z)| := by
    funext x
    rw [PositiveMoments.realCharacter, OctagonalFourier.character_add,
      phaseShift_character z hz, mul_comm]
  rw [he, integral_add_right_eq_self (fun x : OctagonalFourier.Circle =>
    |PositiveMoments.realCharacter 7 x|) (phaseShift z)]
  exact PositiveMoments.abs_seventh_mass

theorem phased_seventh_abs_integrable (z : ℂ) (hz : ‖z‖ = 1) :
    Integrable (fun x : OctagonalFourier.Circle => |(z * fourier 7 x).re|) haarAddCircle := by
  apply Integrable.of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall fun x => by
    simp only [Real.norm_eq_abs, abs_abs]
    simpa only [norm_mul, hz, character_norm, one_mul] using
      Complex.abs_re_le_norm (z * fourier 7 x)

theorem seventh_amplitude_le_of_bound (f : OctagonalFourier.Circle → ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ (1 / 2 : ℝ)) :
    2 * ‖fourierCoeff (fun x => (f x : ℂ)) 7‖ ≤ 2 / Real.pi := by
  have hI : Integrable (fun x : OctagonalFourier.Circle => (f x : ℂ)) haarAddCircle := by
    apply Integrable.of_bound
      (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable (1 / 2)
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb x
  let A : ℂ := fourierCoeff (fun x => (f x : ℂ)) 7
  let z : ℂ := unitDirection A
  have hz : ‖z‖ = 1 := unitDirection_norm A
  have hpair := integral_pairing f hI 7 z
  change (∫ x : OctagonalFourier.Circle, f x * (z * fourier 7 x).re ∂haarAddCircle) =
    (star (unitDirection A) * A).re at hpair
  rw [unitDirection_alignment] at hpair
  simp only [Complex.ofReal_re] at hpair
  have hpoint (x : OctagonalFourier.Circle) :
      2 * (f x * (z * fourier 7 x).re) ≤ |(z * fourier 7 x).re| := by
    have hm := mul_le_mul_of_nonneg_right (hb x) (abs_nonneg (z * fourier 7 x).re)
    have ha := le_abs_self (f x * (z * fourier 7 x).re)
    rw [abs_mul] at ha
    nlinarith
  have h := integral_mono ((pairing_integrable f hI 7 z).const_mul 2)
    (phased_seventh_abs_integrable z hz) hpoint
  rw [integral_const_mul, hpair, phased_seventh_abs_mean z hz] at h
  exact h

theorem actual_curvature_seventh_amplitude (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    2 * ‖curvatureComplexCoefficient K 1 7‖ ≤ 2 / Real.pi := by
  have h := seventh_amplitude_le_of_bound (OctagonalFourier.liftedCurvature K)
    (OctagonalFourier.liftedCurvature_measurable K)
    (OctagonalFourier.liftedCurvature_abs_le K hw)
  simpa only [OctagonalFourier.liftedCurvature_coefficient] using h

/-- This translation aligns the seventh coefficient with the negative real
axis, including the zero-coefficient case. -/
def alignmentShift (f : OctagonalFourier.Circle → ℝ) : OctagonalFourier.Circle :=
  phaseShift (-star (unitDirection (fourierCoeff (fun x => (f x : ℂ)) 7)))

theorem aligned_seventh_coefficient (f : OctagonalFourier.Circle → ℝ) :
    fourierCoeff (fun x => (f (x + alignmentShift f) : ℂ)) 7 =
      -(‖fourierCoeff (fun x => (f x : ℂ)) 7‖ : ℂ) := by
  rw [OctagonalFourier.coefficient_shift (fun x : OctagonalFourier.Circle => (f x : ℂ))]
  unfold alignmentShift
  rw [phaseShift_character _ (by simp [unitDirection_norm])]
  rw [neg_mul, unitDirection_alignment]

/-- The aligned scalar is in the full interval required by the global
exclusion, without an assumed bound on the seventh coefficient. -/
theorem seventh_defect_bounds (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    0 ≤ 2 / Real.pi - 2 * ‖curvatureComplexCoefficient K 1 7‖ ∧
      2 / Real.pi - 2 * ‖curvatureComplexCoefficient K 1 7‖ ≤ 2 / Real.pi := by
  constructor
  · exact sub_nonneg.mpr (actual_curvature_seventh_amplitude K hw)
  · nlinarith [norm_nonneg (curvatureComplexCoefficient K 1 7)]

end Linderholm.SeventhHarmonicBound
