/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.FourierDeficit
public import Linderholm.IntegerResidues
public import Linderholm.IsoscelesMinimum
public import Linderholm.OctagonalFourier

/-!
# The visible support energy and the actual isosceles amplitude

The regular-octagon radius estimate is applied to the actual shifted support
functional. Its eight-point recurrence follows just from constant width.
Fourier translation then identifies the visible class, and infinite Parseval
gives the sharp bound needed in the area envelope.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace Linderholm.VisibleSupport

open RealFourier

theorem octagon_radius {a b G : ℝ} (hG : 0 ≤ G)
    (ha : |a| ≤ G) (hb : |b| ≤ G)
    (hab : |a + b| ≤ Real.sqrt 2 * G) (hsub : |a - b| ≤ Real.sqrt 2 * G) :
    a ^ 2 + b ^ 2 ≤ 2 * (2 - Real.sqrt 2) * G ^ 2 := by
  have hs : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt (2 : ℝ) := by nlinarith
  have hs15 : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by nlinarith
  have hsum : |a| + |b| ≤ Real.sqrt 2 * G := by
    by_cases ha0 : 0 ≤ a
    · by_cases hb0 : 0 ≤ b
      · simpa only [abs_of_nonneg ha0, abs_of_nonneg hb0,
          abs_of_nonneg (add_nonneg ha0 hb0)] using hab
      · have hb0' : b ≤ 0 := le_of_not_ge hb0
        rw [abs_of_nonneg (sub_nonneg.mpr (hb0'.trans ha0))] at hsub
        simpa only [abs_of_nonneg ha0, abs_of_nonpos hb0', sub_eq_add_neg] using hsub
    · have ha0' : a ≤ 0 := le_of_not_ge ha0
      by_cases hb0 : 0 ≤ b
      · rw [abs_of_nonpos (sub_nonpos.mpr (ha0'.trans hb0)), neg_sub] at hsub
        simpa only [abs_of_nonpos ha0', abs_of_nonneg hb0, sub_eq_add_neg, add_comm] using hsub
      · have hb0' : b ≤ 0 := le_of_not_ge hb0
        simpa only [abs_of_nonpos ha0', abs_of_nonpos hb0',
          abs_of_nonpos (add_nonpos ha0' hb0'), neg_add] using hab
  have hsG : (Real.sqrt 2 * G) ^ 2 = 2 * G ^ 2 := by rw [mul_pow, hs2]
  have hxy : |a| ^ 2 + |b| ^ 2 ≤ 2 * (2 - Real.sqrt 2) * G ^ 2 := by
    by_cases hu : |a| + |b| ≤ G
    · have h₁ := mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ G + (|a| + |b|) by positivity)
      have h₂ := mul_nonneg (abs_nonneg a) (abs_nonneg b)
      have h₃ := mul_nonneg (show 0 ≤ 3 - 2 * Real.sqrt 2 by linarith) (sq_nonneg G)
      nlinarith
    · have hu' : G ≤ |a| + |b| := le_of_not_ge hu
      have h₁ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      have h₂ := mul_nonneg (sub_nonneg.mpr hsum)
        (show 0 ≤ Real.sqrt 2 * G + (|a| + |b|) - 2 * G by
          nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 2 - 1 by linarith) hG])
      nlinarith
  simpa only [sq_abs] using hxy

def shiftDifference (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * f (t + Real.pi / 4) - f t - f (t + Real.pi / 2)

theorem shiftDifference_relations {f : ℝ → ℝ}
    (ha : ∀ t, f (t + Real.pi) = -f t) (t : ℝ) :
    shiftDifference f t + shiftDifference f (t + Real.pi / 2) =
        -(Real.sqrt 2 * shiftDifference f (t + Real.pi / 4)) ∧
      shiftDifference f t - shiftDifference f (t + Real.pi / 2) =
        Real.sqrt 2 * shiftDifference f (t + 3 * Real.pi / 4) := by
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold shiftDifference
  rw [show t + Real.pi / 2 + Real.pi / 4 = t + 3 * Real.pi / 4 by ring,
    show t + Real.pi / 2 + Real.pi / 2 = t + Real.pi by ring,
    show t + Real.pi / 4 + Real.pi / 4 = t + Real.pi / 2 by ring,
    show t + Real.pi / 4 + Real.pi / 2 = t + 3 * Real.pi / 4 by ring,
    show t + 3 * Real.pi / 4 + Real.pi / 4 = t + Real.pi by ring,
    show t + 3 * Real.pi / 4 + Real.pi / 2 = (t + Real.pi / 4) + Real.pi by ring,
    ha t, ha (t + Real.pi / 4)]
  constructor <;> ring_nf <;> simp only [hs] <;> ring

theorem oscillation_eq_shiftDifference (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    isoscelesOscillation K t = shiftDifference (centeredSupport K 1) t := by
  have h₁ := angularSupport_antipodal K hw t
  have h₂ := angularSupport_antipodal K hw (t + Real.pi / 2)
  rw [show t + Real.pi / 2 + Real.pi = t + 3 * Real.pi / 2 by ring] at h₂
  unfold isoscelesOscillation isoscelesLeg SupportModel.leg SupportModel.legMean
    shiftDifference centeredSupport
  nlinarith

theorem oscillation_pair_bound (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    isoscelesOscillation K t ^ 2 + isoscelesOscillation K (t + Real.pi / 2) ^ 2 ≤
      2 * (2 - Real.sqrt 2) * isoscelesAmplitude K ^ 2 := by
  have hb := (isoscelesAmplitude_spec K hw).1
  have hrel := shiftDifference_relations (centeredSupport_antipodal K hw) t
  simp only [← oscillation_eq_shiftDifference K hw] at hrel
  apply octagon_radius (isoscelesAmplitude_bounds K hw).1 (hb t) (hb (t + Real.pi / 2))
  · rw [hrel.1, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left (hb (t + Real.pi / 4)) (Real.sqrt_nonneg 2)
  · rw [hrel.2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left (hb (t + 3 * Real.pi / 4)) (Real.sqrt_nonneg 2)

/-- The sharp mean-square bound is proved for the actual global oscillation. -/
theorem oscillation_mean_square_le (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, isoscelesOscillation K t ^ 2 ≤
      (2 - Real.sqrt 2) * isoscelesAmplitude K ^ 2 := by
  have hc := isoscelesOscillation_continuous K
  have hp : Function.Periodic (fun t => isoscelesOscillation K t ^ 2) (2 * Real.pi) := by
    intro t
    change isoscelesOscillation K (t + 2 * Real.pi) ^ 2 = isoscelesOscillation K t ^ 2
    rw [isoscelesOscillation_periodic K hw t]
  have hi : IntervalIntegrable (fun t => isoscelesOscillation K t ^ 2) volume 0
      (2 * Real.pi) := (hc.pow 2).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => isoscelesOscillation K (t + Real.pi / 2) ^ 2)
      volume 0 (2 * Real.pi) :=
    ((hc.comp (continuous_id.add continuous_const)).pow 2).intervalIntegrable _ _
  have hbound := intervalIntegral.integral_mono
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity) (hi.add hj)
    (show IntervalIntegrable (fun _ : ℝ =>
      2 * (2 - Real.sqrt 2) * isoscelesAmplitude K ^ 2) volume 0 (2 * Real.pi) by simp)
    (oscillation_pair_bound K hw)
  rw [intervalIntegral.integral_add hi hj, periodic_integral_shift hp,
    intervalIntegral.integral_const] at hbound
  simp only [sub_zero, smul_eq_mul] at hbound
  apply (inv_mul_le_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)).mpr
  nlinarith

theorem shiftDifference_coefficient {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (n : ℤ) :
    complexCoefficient (shiftDifference f) n =
      ((Real.sqrt 2 : ℂ) * kernel n (-(Real.pi / 4)) - 1 -
        kernel n (-(Real.pi / 2))) * complexCoefficient f n := by
  have h₁ : Continuous (fun t => f (t + Real.pi / 4)) :=
    hf.comp (continuous_id.add continuous_const)
  have h₂ : Continuous (fun t => f (t + Real.pi / 2)) :=
    hf.comp (continuous_id.add continuous_const)
  have h₃ : Continuous (fun t => Real.sqrt 2 * f (t + Real.pi / 4)) :=
    continuous_const.mul h₁
  have h₄ : Continuous (fun t => Real.sqrt 2 * f (t + Real.pi / 4) - f t) := h₃.sub hf
  unfold shiftDifference
  rw [complexCoefficient_sub_of_continuous h₄ h₂,
    complexCoefficient_sub_of_continuous h₃ hf,
    complexCoefficient_const_mul, complexCoefficient_shift f hp,
    complexCoefficient_shift f hp]
  simp only [Complex.real_smul]
  ring

theorem kernel_step (n : ℤ) :
    kernel n (-(Real.pi / 4)) = fourier n OctagonalFourier.step := by
  rw [kernel_eq_fourier]
  have he : ((-(Real.pi / 4) : ℝ) : AddCircle (2 * Real.pi)) =
      -OctagonalFourier.step := by simp [OctagonalFourier.step]
  rw [he, OctagonalFourier.character_neg_argument]

theorem kernel_two_step (n : ℤ) :
    kernel n (-(Real.pi / 2)) = (fourier n OctagonalFourier.step) ^ 2 := by
  rw [show -(Real.pi / 2) = -(Real.pi / 4) + -(Real.pi / 4) by ring,
    kernel_add, kernel_step, pow_two]

theorem class_three_character (m : ℤ) :
    fourier (8 * m + 3) OctagonalFourier.step =
      (⟨-Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) := by
  have hzero : (8 * m) • OctagonalFourier.step = 0 := by
    rw [mul_comm (8 : ℤ) m, mul_zsmul, OctagonalFourier.eight_step, smul_zero]
  have hreduce : fourier (8 * m + 3) OctagonalFourier.step =
      fourier 3 OctagonalFourier.step := by
    simp only [fourier_apply, add_zsmul, hzero, zero_add]
  rw [hreduce]
  have hw := congrArg conj (OctagonalFourier.weight_formula (3 : Fin 8))
  change conj (fourier (-1) ((3 : ℕ) • OctagonalFourier.step)) = _ at hw
  have he : conj (fourier (-1) ((3 : ℕ) • OctagonalFourier.step)) =
      fourier 3 OctagonalFourier.step := by
    rw [fourier_neg]
    change star (star (fourier 1 ((3 : ℕ) • OctagonalFourier.step))) = _
    rw [star_star]
    simp only [fourier_apply, one_zsmul]
    rfl
  rw [he] at hw
  exact hw.trans (by
    apply Complex.ext <;>
      simp [OctagonalFourier.weightRe, OctagonalFourier.weightIm] <;> ring)

theorem oscillation_visible_coefficient_norm_sq (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (m : ℤ) :
    ‖complexCoefficient (isoscelesOscillation K) (8 * m + 3)‖ ^ 2 =
      8 * ‖complexCoefficient (centeredSupport K 1) (8 * m + 3)‖ ^ 2 := by
  have he : isoscelesOscillation K = shiftDifference (centeredSupport K 1) :=
    funext (oscillation_eq_shiftDifference K hw)
  rw [he, shiftDifference_coefficient (centeredSupport_continuous K 1)
    (centeredSupport_periodic K 1), kernel_step, kernel_two_step, class_three_character,
    norm_mul, mul_pow]
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmult : ‖(Real.sqrt 2 : ℂ) * (⟨-Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) - 1 -
      (⟨-Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 2‖ ^ 2 = 8 := by
    have he : (Real.sqrt 2 : ℂ) * (⟨-Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) - 1 -
        (⟨-Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ : ℂ) ^ 2 = (⟨-2, 2⟩ : ℂ) := by
      apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith
    rw [he]
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  rw [hmult]

def supportEnergy (K : ConvexBody) : ℝ :=
  4 * ∑' m : ℤ, ‖complexCoefficient (centeredSupport K 1) (8 * m + 3)‖ ^ 2

/-- The exact visible support-energy bound, with the actual amplitude G. -/
theorem supportEnergy_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    supportEnergy K ≤ ((2 - Real.sqrt 2) / 4) * isoscelesAmplitude K ^ 2 := by
  let a : ℤ → ℝ := fun n => ‖complexCoefficient (isoscelesOscillation K) n‖ ^ 2
  have hp := bounded_parseval (isoscelesOscillation_continuous K).measurable
    (isoscelesAmplitude_spec K hw).1
  have hneg : ∀ n, a (-n) = a n := by
    intro n
    simp only [a, complexCoefficient_neg_index, Complex.norm_conj]
  have heven : ∀ n : ℤ, a (2 * n) = 0 := by
    intro n
    have hnat (k : ℕ) : complexCoefficient (isoscelesOscillation K) ((2 * k : ℕ) : ℤ) = 0 :=
      complexCoefficient_even_zero (isoscelesOscillation_continuous K).measurable
        (isoscelesAmplitude_spec K hw).1
        (Filter.Eventually.of_forall (isoscelesOscillation_antipodal K hw)) k
    cases n with
    | ofNat k =>
        change ‖complexCoefficient (isoscelesOscillation K) (2 * (k : ℤ))‖ ^ 2 = 0
        have h : complexCoefficient (isoscelesOscillation K) (2 * (k : ℤ)) = 0 := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat k
        simp [h]
    | negSucc k =>
        have he : 2 * Int.negSucc k = -((2 * (k + 1) : ℕ) : ℤ) := by omega
        simp only [a, he, complexCoefficient_neg_index, Complex.norm_conj, hnat,
          norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hsplit := IntegerResidues.sum_two_odd_classes hp.summable hneg heven
  have hnonneg : 0 ≤ ∑' m : ℤ, a (8 * m + 1) := tsum_nonneg fun _ => sq_nonneg _
  have heq : (∑' m : ℤ, a (8 * m + 3)) = 2 * supportEnergy K := by
    simp only [a, oscillation_visible_coefficient_norm_sq K hw, tsum_mul_left, supportEnergy]
    ring
  rw [heq, hp.tsum_eq] at hsplit
  have hb := oscillation_mean_square_le K hw
  nlinarith

end Linderholm.VisibleSupport
