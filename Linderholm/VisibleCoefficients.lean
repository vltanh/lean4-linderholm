/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CircleRealTools
public import Linderholm.VisibleSupport

/-!
# Sharp individual visible Fourier bounds

The regular octagon is a Minkowski sum of line segments. Its support
function is a sum of absolute linear forms, each with exact Haar mean
`2 / π`. The resulting perimeter bound controls the support oscillation
and the visible curvature coefficients of a body of width one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set AddCircle
open scoped ComplexConjugate

namespace Linderholm.VisibleCoefficients

open CircleRealTools JointHarmonicIntegration RealFourier

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_sum_of_octagon {a b G : ℝ}
    (hab : |a + b| ≤ Real.sqrt 2 * G) (hsub : |a - b| ≤ Real.sqrt 2 * G) :
    |a| + |b| ≤ Real.sqrt 2 * G := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · simpa only [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)] using hab
    · have hb' := le_of_not_ge hb
      rw [abs_of_nonneg (sub_nonneg.mpr (hb'.trans ha))] at hsub
      simpa only [abs_of_nonneg ha, abs_of_nonpos hb', sub_eq_add_neg] using hsub
  · have ha' := le_of_not_ge ha
    by_cases hb : 0 ≤ b
    · rw [abs_of_nonpos (sub_nonpos.mpr (ha'.trans hb)), neg_sub] at hsub
      simpa only [abs_of_nonpos ha', abs_of_nonneg hb, sub_eq_add_neg, add_comm] using hsub
    · have hb' := le_of_not_ge hb
      simpa only [abs_of_nonpos ha', abs_of_nonpos hb',
        abs_of_nonpos (add_nonpos ha' hb'), neg_add] using hab

theorem abs_sum_add_abs_difference (c d : ℝ) :
    |c + d| + |c - d| = 2 * max |c| |d| := by
  by_cases hc : 0 ≤ c
  · by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hc, abs_of_nonneg hd, abs_of_nonneg (add_nonneg hc hd)]
      rcases le_total c d with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    · have hd' : d ≤ 0 := le_of_not_ge hd
      rw [abs_of_nonneg hc, abs_of_nonpos hd', abs_of_nonneg (by linarith : 0 ≤ c - d)]
      rcases le_total c (-d) with h | h
      · rw [max_eq_right h, abs_of_nonpos (by linarith : c + d ≤ 0)]
        ring
      · rw [max_eq_left h, abs_of_nonneg (by linarith : 0 ≤ c + d)]
        ring
  · have hc' : c ≤ 0 := le_of_not_ge hc
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonpos hc', abs_of_nonneg hd, abs_of_nonpos (by linarith : c - d ≤ 0)]
      rcases le_total (-c) d with h | h
      · rw [max_eq_right h, abs_of_nonneg (by linarith : 0 ≤ c + d)]
        ring
      · rw [max_eq_left h, abs_of_nonpos (by linarith : c + d ≤ 0)]
        ring
    · have hd' : d ≤ 0 := le_of_not_ge hd
      rw [abs_of_nonpos hc', abs_of_nonpos hd', abs_of_nonpos (add_nonpos hc' hd')]
      rcases le_total (-c) (-d) with h | h
      · rw [max_eq_right h, abs_of_nonneg (by linarith : 0 ≤ c - d)]
        ring
      · rw [max_eq_left h, abs_of_nonpos (by linarith : c - d ≤ 0)]
        ring

theorem octagon_dual_bound {a b c d G : ℝ}
    (ha : |a| ≤ G) (hb : |b| ≤ G)
    (hab : |a + b| ≤ Real.sqrt 2 * G) (hsub : |a - b| ≤ Real.sqrt 2 * G) :
    a * c + b * d ≤ (Real.sqrt 2 - 1) * G *
      (|c| + |d| + (Real.sqrt 2 / 2) * (|c + d| + |c - d|)) := by
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs := abs_sum_of_octagon hab hsub
  have hbase : a * c + b * d ≤ |a| * |c| + |b| * |d| := by
    simpa only [abs_mul] using add_le_add (le_abs_self (a * c)) (le_abs_self (b * d))
  rw [abs_sum_add_abs_difference]
  rcases le_total |d| |c| with h | h
  · rw [max_eq_left h]
    have h₁ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)
    have h₂ := mul_le_mul_of_nonneg_right hs (abs_nonneg d)
    have hbound : a * c + b * d ≤ G * |c| + (Real.sqrt 2 - 1) * G * |d| := by nlinarith
    have he : (Real.sqrt 2 - 1) * G *
        (|c| + |d| + Real.sqrt 2 / 2 * (2 * |c|)) =
        G * |c| + (Real.sqrt 2 - 1) * G * |d| := by
      ring_nf
      rw [hs2]
      ring
    exact he.symm ▸ hbound
  · rw [max_eq_right h]
    have h₁ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)
    have h₂ := mul_le_mul_of_nonneg_right hs (abs_nonneg c)
    have hbound : a * c + b * d ≤ (Real.sqrt 2 - 1) * G * |c| + G * |d| := by nlinarith
    have he : (Real.sqrt 2 - 1) * G *
        (|c| + |d| + Real.sqrt 2 / 2 * (2 * |d|)) =
        (Real.sqrt 2 - 1) * G * |c| + G * |d| := by
      ring_nf
      rw [hs2]
      ring
    exact he.symm ▸ hbound

def diagonalMinus : ℂ := ⟨Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩
def diagonalPlus : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩

theorem diagonal_norm : ‖diagonalMinus‖ = 1 ∧ ‖diagonalPlus‖ = 1 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h₁ : ‖diagonalMinus‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [diagonalMinus, Complex.normSq_apply]
    nlinarith
  have h₂ : ‖diagonalPlus‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [diagonalPlus, Complex.normSq_apply]
    nlinarith
  constructor <;> nlinarith [norm_nonneg diagonalMinus, norm_nonneg diagonalPlus]

def dualMajorant (n : ℤ) (z : ℂ) (x : OctagonalFourier.Circle) : ℝ :=
  |(z * fourier n x).re| + |(z * fourier n x).im| +
    (Real.sqrt 2 / 2) * (|(z * fourier n x).re + (z * fourier n x).im| +
      |(z * fourier n x).re - (z * fourier n x).im|)

theorem dualMajorant_decomposition (n : ℤ) (z : ℂ) (x : OctagonalFourier.Circle) :
    dualMajorant n z x = |(z * fourier n x).re| + |((-Complex.I * z) * fourier n x).re| +
      |((diagonalMinus * z) * fourier n x).re| + |((diagonalPlus * z) * fourier n x).re| := by
  have hi : ((-Complex.I * z) * fourier n x).re = (z * fourier n x).im := by
    rw [mul_assoc]
    simp [Complex.mul_re]
  have hm : ((diagonalMinus * z) * fourier n x).re =
      (Real.sqrt 2 / 2) * ((z * fourier n x).re + (z * fourier n x).im) := by
    rw [mul_assoc]
    simp only [diagonalMinus, Complex.mul_re]
    ring
  have hp : ((diagonalPlus * z) * fourier n x).re =
      (Real.sqrt 2 / 2) * ((z * fourier n x).re - (z * fourier n x).im) := by
    rw [mul_assoc]
    simp only [diagonalPlus, Complex.mul_re]
    ring
  rw [hi, hm, hp, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ Real.sqrt 2 / 2 by positivity)]
  unfold dualMajorant
  ring

theorem dualMajorant_integrable (n : ℤ) (z : ℂ) :
    Integrable (dualMajorant n z) haarAddCircle := by
  have he := funext (dualMajorant_decomposition n z)
  rw [he]
  exact (((phased_abs_integrable n z).add (phased_abs_integrable n (-Complex.I * z))).add
    (phased_abs_integrable n (diagonalMinus * z))).add
      (phased_abs_integrable n (diagonalPlus * z))

theorem dualMajorant_mean (n : ℤ) (hn : n ≠ 0) (z : ℂ) (hz : ‖z‖ = 1) :
    (∫ x : OctagonalFourier.Circle, dualMajorant n z x ∂haarAddCircle) = 8 / Real.pi := by
  simp_rw [dualMajorant_decomposition]
  have h₁ := integral_add
    (((phased_abs_integrable n z).add (phased_abs_integrable n (-Complex.I * z))).add
      (phased_abs_integrable n (diagonalMinus * z))) (phased_abs_integrable n (diagonalPlus * z))
  have h₂ := integral_add ((phased_abs_integrable n z).add (phased_abs_integrable n (-Complex.I * z)))
    (phased_abs_integrable n (diagonalMinus * z))
  simp only [Pi.add_apply] at h₁ h₂
  rw [h₁, h₂, integral_add (phased_abs_integrable n z) (phased_abs_integrable n (-Complex.I * z))]
  rw [phased_abs_mean n hn z hz,
    phased_abs_mean n hn (-Complex.I * z) (by simp [norm_mul, hz]),
    phased_abs_mean n hn (diagonalMinus * z) (by rw [norm_mul, diagonal_norm.1, hz, one_mul]),
    phased_abs_mean n hn (diagonalPlus * z) (by rw [norm_mul, diagonal_norm.2, hz, one_mul])]
  ring

/-- A pair of functions in the octagon, with the exact quarter-turn
coefficient relation, has the sharp perimeter coefficient bound. -/
theorem coefficient_le_of_octagon (f g : OctagonalFourier.Circle → ℝ)
    (hf : Integrable (fun x => (f x : ℂ)) haarAddCircle)
    (hg : Integrable (fun x => (g x : ℂ)) haarAddCircle)
    (n : ℤ) (hn : n ≠ 0) {G : ℝ}
    (ho : ∀ x, |f x| ≤ G ∧ |g x| ≤ G ∧ |f x + g x| ≤ Real.sqrt 2 * G ∧
      |f x - g x| ≤ Real.sqrt 2 * G)
    (hcoeff : fourierCoeff (fun x => (g x : ℂ)) n =
      -Complex.I * fourierCoeff (fun x => (f x : ℂ)) n) :
    2 * ‖fourierCoeff (fun x => (f x : ℂ)) n‖ ≤ 8 * (Real.sqrt 2 - 1) * G / Real.pi := by
  let A := fourierCoeff (fun x => (f x : ℂ)) n
  let z := unitDirection A
  have hz : ‖z‖ = 1 := unitDirection_norm A
  have hp₁ := integral_pairing f hf n z
  have hp₂ := integral_pairing g hg n (-Complex.I * z)
  have hleft : (star z * A).re = ‖A‖ := by
    simpa only [z, unitDirection_alignment, Complex.ofReal_re]
  have hright : (star (-Complex.I * z) * (-Complex.I * A)).re = ‖A‖ := by
    have he : star (-Complex.I * z) * (-Complex.I * A) = star z * A := by
      simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      ring_nf
      simp [Complex.I_sq]
    rw [he, hleft]
  change (∫ x, f x * (z * fourier n x).re ∂haarAddCircle) = (star z * A).re at hp₁
  rw [hleft] at hp₁
  rw [hcoeff] at hp₂
  change (∫ x, g x * ((-Complex.I * z) * fourier n x).re ∂haarAddCircle) =
    (star (-Complex.I * z) * (-Complex.I * A)).re at hp₂
  rw [hright] at hp₂
  have hi (x : OctagonalFourier.Circle) : ((-Complex.I * z) * fourier n x).re = (z * fourier n x).im := by
    rw [mul_assoc]
    simp [Complex.mul_re]
  have hpoint (x : OctagonalFourier.Circle) : f x * (z * fourier n x).re +
      g x * ((-Complex.I * z) * fourier n x).re ≤
      ((Real.sqrt 2 - 1) * G) * dualMajorant n z x := by
    rw [hi]
    exact octagon_dual_bound (ho x).1 (ho x).2.1 (ho x).2.2.1 (ho x).2.2.2
  have h := integral_mono ((pairing_integrable f hf n z).add
    (pairing_integrable g hg n (-Complex.I * z)))
    ((dualMajorant_integrable n z).const_mul ((Real.sqrt 2 - 1) * G)) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add (pairing_integrable f hf n z) (pairing_integrable g hg n (-Complex.I * z)),
    hp₁, hp₂, integral_const_mul, dualMajorant_mean n hn z hz] at h
  convert h using 1 <;> ring

theorem actual_octagon (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    |isoscelesOscillation K t| ≤ isoscelesAmplitude K ∧
    |isoscelesOscillation K (t + Real.pi / 2)| ≤ isoscelesAmplitude K ∧
    |isoscelesOscillation K t + isoscelesOscillation K (t + Real.pi / 2)| ≤
      Real.sqrt 2 * isoscelesAmplitude K ∧
    |isoscelesOscillation K t - isoscelesOscillation K (t + Real.pi / 2)| ≤
      Real.sqrt 2 * isoscelesAmplitude K := by
  have hb := (isoscelesAmplitude_spec K hw).1
  have hr := VisibleSupport.shiftDifference_relations (centeredSupport_antipodal K hw) t
  simp only [← VisibleSupport.oscillation_eq_shiftDifference K hw] at hr
  refine ⟨hb t, hb _, ?_, ?_⟩
  · rw [hr.1, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left (hb _) (Real.sqrt_nonneg 2)
  · rw [hr.2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left (hb _) (Real.sqrt_nonneg 2)

theorem class_three_quarter_character (m : ℤ) :
    fourier (8 * m + 3) ((Real.pi / 2 : ℝ) : OctagonalFourier.Circle) = -Complex.I := by
  have he : ((Real.pi / 2 : ℝ) : OctagonalFourier.Circle) = (2 : ℕ) • OctagonalFourier.step := by
    rw [OctagonalFourier.step, ← AddCircle.coe_nsmul]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  rw [he, OctagonalFourier.character_nsmul, VisibleSupport.class_three_character]
  apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem actual_oscillation_coefficient_le (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (m : ℤ) :
    2 * ‖complexCoefficient (isoscelesOscillation K) (8 * m + 3)‖ ≤
      8 * (Real.sqrt 2 - 1) * isoscelesAmplitude K / Real.pi := by
  let f := lift (isoscelesOscillation K) (isoscelesOscillation_continuous K)
    (isoscelesOscillation_periodic K hw)
  let g : OctagonalFourier.Circle → ℝ := fun x => f (x + ((Real.pi / 2 : ℝ) : OctagonalFourier.Circle))
  have hf := complex_integrable_of_bound f.continuous.measurable
    (lift_bound _ _ _ (isoscelesAmplitude_spec K hw).1)
  have hg : Integrable (fun x => (g x : ℂ)) haarAddCircle := hf.comp_add_right _
  have ho : ∀ x, |f x| ≤ isoscelesAmplitude K ∧ |g x| ≤ isoscelesAmplitude K ∧
      |f x + g x| ≤ Real.sqrt 2 * isoscelesAmplitude K ∧
      |f x - g x| ≤ Real.sqrt 2 * isoscelesAmplitude K := by
    intro x
    obtain ⟨t, rfl⟩ := exists_real_representative x
    simpa only [f, g, ← AddCircle.coe_add, lift_coe] using actual_octagon K hw t
  have hc : fourierCoeff (fun x => (g x : ℂ)) (8 * m + 3) =
      -Complex.I * fourierCoeff (fun x => (f x : ℂ)) (8 * m + 3) := by
    dsimp only [g]
    rw [OctagonalFourier.coefficient_shift (fun x : OctagonalFourier.Circle => (f x : ℂ)),
      class_three_quarter_character]
  have h := coefficient_le_of_octagon f g hf hg (8 * m + 3) (by omega) ho hc
  simpa only [f, lift_coefficient] using h

def visibleConstant : ℝ := 4 * (Real.sqrt 2 - 1) / (Real.pi * Real.sqrt 2)

theorem actual_visible_curvature_coefficient_le (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (m : ℤ) :
    2 * ‖complexCoefficient (centeredCurvature K 1) (8 * m + 3)‖ ≤
      (((8 * m + 3 : ℤ) : ℝ) ^ 2 - 1) * visibleConstant * isoscelesAmplitude K := by
  let n : ℤ := 8 * m + 3
  let d : ℝ := (n : ℝ) ^ 2 - 1
  have hn : n ≤ -5 ∨ 3 ≤ n := by dsimp [n]; omega
  have hd : 0 < d := by
    rcases hn with hn | hn
    · have h : (n : ℝ) ≤ -5 := by exact_mod_cast hn
      dsimp [d]
      nlinarith
    · have h : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp [d]
      nlinarith
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnrm : ‖complexCoefficient (isoscelesOscillation K) n‖ =
      2 * Real.sqrt 2 * ‖complexCoefficient (centeredSupport K 1) n‖ := by
    have hsq := VisibleSupport.oscillation_visible_coefficient_norm_sq K hw m
    change ‖complexCoefficient (isoscelesOscillation K) n‖ ^ 2 =
      8 * ‖complexCoefficient (centeredSupport K 1) n‖ ^ 2 at hsq
    have he : (2 * Real.sqrt 2 * ‖complexCoefficient (centeredSupport K 1) n‖) ^ 2 =
        8 * ‖complexCoefficient (centeredSupport K 1) n‖ ^ 2 := by
      ring_nf
      rw [hs2]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans he.symm)
  have hcurv : ‖complexCoefficient (centeredCurvature K 1) n‖ =
      d * ‖complexCoefficient (centeredSupport K 1) n‖ := by
    rw [centered_curvature_coefficient_int K hw, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (by dsimp [d] at hd; linarith : 1 - (n : ℝ) ^ 2 ≤ 0)]
    dsimp [d]
    ring
  have hcoef := actual_oscillation_coefficient_le K hw m
  change 2 * ‖complexCoefficient (isoscelesOscillation K) n‖ ≤
    8 * (Real.sqrt 2 - 1) * isoscelesAmplitude K / Real.pi at hcoef
  rw [hnrm] at hcoef
  have hsupp : 2 * ‖complexCoefficient (centeredSupport K 1) n‖ ≤
      visibleConstant * isoscelesAmplitude K := by
    apply (le_of_mul_le_mul_left _ hs)
    unfold visibleConstant
    have hid : Real.sqrt 2 * (4 * (Real.sqrt 2 - 1) / (Real.pi * Real.sqrt 2) *
        isoscelesAmplitude K) = 4 * (Real.sqrt 2 - 1) * isoscelesAmplitude K / Real.pi := by
      field_simp [Real.pi_ne_zero, ne_of_gt hs]
    rw [hid]
    convert mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (1 / 2 : ℝ) by norm_num) using 1 <;> ring
  have h := mul_le_mul_of_nonneg_left hsupp hd.le
  change 2 * ‖complexCoefficient (centeredCurvature K 1) n‖ ≤ d * visibleConstant * isoscelesAmplitude K
  rw [hcurv]
  nlinarith

theorem actual_visible_three_five_eleven (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    2 * ‖curvatureComplexCoefficient K 1 3‖ ≤ 8 * visibleConstant * isoscelesAmplitude K ∧
    2 * ‖curvatureComplexCoefficient K 1 5‖ ≤ 24 * visibleConstant * isoscelesAmplitude K ∧
    2 * ‖curvatureComplexCoefficient K 1 11‖ ≤ 120 * visibleConstant * isoscelesAmplitude K := by
  have h₃ := actual_visible_curvature_coefficient_le K hw 0
  have h₅ := actual_visible_curvature_coefficient_le K hw (-1)
  have h₁₁ := actual_visible_curvature_coefficient_le K hw 1
  norm_num [curvatureComplexCoefficient_eq, complexCoefficient_neg_index, Complex.norm_conj] at h₃ h₅ h₁₁ ⊢
  exact ⟨h₃, h₅, h₁₁⟩

end Linderholm.VisibleCoefficients
