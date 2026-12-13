/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CurvaturePerturbationEnergy
public import Linderholm.SupportFourier
public import Linderholm.SpectralEnvelope
public import Linderholm.OddGreen
public import Linderholm.HeptagonIsosceles

/-!
# Quadratic response of the actual containing-triangle functional

The triangle functional evaluates the support Fourier series at its supporting
directions. The translation modes cancel, and Cauchy–Schwarz bounds the odd
series by the curvature perturbation energy and the multiplier trace, which
is evaluated using the odd Green series.
-/

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate

namespace Linderholm.QuadraticTriangleResponse

open RealFourier CurvaturePerturbationEnergy
open ResidualTrig (phase)

def multiplier (n : ℤ) (α : ℝ) : ℂ :=
  phase ((n : ℝ) * α) - (Real.cos α : ℂ) -
    (Real.sin α : ℂ) * phase ((n : ℝ) * (Real.pi / 2))

def response (K : ConvexBody) (t α : ℝ) : ℝ :=
  supportDifference K (t + α) - Real.cos α * supportDifference K t -
    Real.sin α * supportDifference K (t + Real.pi / 2)

def supportTerm (K : ConvexBody) (t α : ℝ) (n : ℤ) : ℂ :=
  complexCoefficient (supportDifference K) n * phase ((n : ℝ) * t) * multiplier n α

def denominator (k : ℕ) : ℝ := (2 * (k : ℝ) + 3) ^ 2 - 1

def curvatureMode (K : ConvexBody) (k : ℕ) : ℂ :=
  2 * complexCoefficient (curvatureDifference K) ((2 * k + 3 : ℕ) : ℤ)

def responseMode (K : ConvexBody) (t α : ℝ) (k : ℕ) : ℝ :=
  (-curvatureMode K k * phase ((2 * (k : ℝ) + 3) * t) *
    multiplier ((2 * k + 3 : ℕ) : ℤ) α / (denominator k : ℂ)).re

theorem denominator_pos (k : ℕ) : 0 < denominator k := by
  unfold denominator
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem multiplier_first (α : ℝ) : multiplier 1 α = 0 := by
  apply Complex.ext <;> simp [multiplier, phase, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem multiplier_neg (n : ℤ) (α : ℝ) : multiplier (-n) α = conj (multiplier n α) := by
  simp only [multiplier, Int.cast_neg, neg_mul, BlochGreen.phase_neg, map_sub,
    map_mul, Complex.conj_ofReal, Complex.star_def]

theorem supportTerm_neg (K : ConvexBody) (t α : ℝ) (n : ℤ) :
    supportTerm K t α (-n) = conj (supportTerm K t α n) := by
  simp only [supportTerm, complexCoefficient_neg_index, Int.cast_neg, neg_mul,
    BlochGreen.phase_neg, multiplier_neg, map_mul, Complex.star_def]

theorem supportDifference_even (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (n : ℤ) :
    complexCoefficient (supportDifference K) (2 * n) = 0 := by
  rw [supportDifference_coefficient K hw, centeredSupport_even_int_zero K hw,
    centeredSupport_even_int_zero heptagonBody reuleauxHeptagon_constantWidth, sub_self]

theorem supportDifference_hasSum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    HasSum (fun n : ℤ => complexCoefficient (supportDifference K) n * phase ((n : ℝ) * t))
      (supportDifference K t : ℂ) := by
  convert (SupportFourier.support_hasSum K hw t).sub
    (SupportFourier.support_hasSum heptagonBody reuleauxHeptagon_constantWidth t) using 1
  · funext n
    rw [supportDifference_coefficient K hw]
    ring
  · simp only [supportDifference, centeredSupport]
    push_cast
    ring

theorem response_complex_hasSum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t α : ℝ) :
    HasSum (supportTerm K t α) (response K t α : ℂ) := by
  convert ((supportDifference_hasSum K hw (t + α)).sub
    ((supportDifference_hasSum K hw t).mul_left (Real.cos α : ℂ))).sub
    ((supportDifference_hasSum K hw (t + Real.pi / 2)).mul_left (Real.sin α : ℂ)) using 1
  · funext n
    simp only [supportTerm, multiplier, mul_add, ResidualTrig.phase_add]
    ring
  · simp only [response]
    push_cast
    ring

theorem response_support_hasSum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t α : ℝ) :
    HasSum (fun k : ℕ => 2 * (supportTerm K t α ((2 * k + 3 : ℕ) : ℤ)).re)
      (response K t α) := by
  have hz : supportTerm K t α 0 = 0 := by
    unfold supportTerm
    rw [show (0 : ℤ) = 2 * 0 by norm_num, supportDifference_even K hw]
    simp
  have hs := Complex.hasSum_re ((response_complex_hasSum K hw t α).nat_add_neg)
  simp only [hz, add_zero, Complex.ofReal_re] at hs
  have hnat : HasSum (fun n : ℕ => 2 * (supportTerm K t α (n : ℤ)).re)
      (response K t α) := by
    convert hs using 1
    funext n
    rw [supportTerm_neg]
    simp only [Complex.add_re, Complex.conj_re]
    ring
  apply hasSum_odd_from_three hnat
  · intro k
    unfold supportTerm
    rw [show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by omega, supportDifference_even K hw]
    simp
  · simp [supportTerm, multiplier_first]

theorem responseMode_eq (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (t α : ℝ) (k : ℕ) : responseMode K t α k =
      2 * (supportTerm K t α ((2 * k + 3 : ℕ) : ℤ)).re := by
  have hd : (denominator k : ℂ) ≠ 0 := by exact_mod_cast (denominator_pos k).ne'
  have hk : (((2 * k + 3 : ℕ) : ℤ) : ℝ) = 2 * (k : ℝ) + 3 := by
    rw [Int.cast_natCast]
    push_cast <;> rfl
  have he : -curvatureMode K k / (denominator k : ℂ) =
      2 * complexCoefficient (supportDifference K) ((2 * k + 3 : ℕ) : ℤ) := by
    rw [curvatureMode, coefficient_relation K hw, Complex.real_smul]
    rw [hk, div_eq_iff hd]
    have hscale : ((1 - (2 * (k : ℝ) + 3) ^ 2 : ℝ) : ℂ) = -(denominator k : ℂ) := by
      rw [← Complex.ofReal_neg]
      congr 1
      unfold denominator
      ring
    rw [hscale]
    ring
  have hmode : -curvatureMode K k * phase ((2 * (k : ℝ) + 3) * t) *
      multiplier ((2 * k + 3 : ℕ) : ℤ) α / (denominator k : ℂ) =
      2 * supportTerm K t α ((2 * k + 3 : ℕ) : ℤ) := by
    rw [show -curvatureMode K k * phase ((2 * (k : ℝ) + 3) * t) *
        multiplier ((2 * k + 3 : ℕ) : ℤ) α / (denominator k : ℂ) =
        (-curvatureMode K k / (denominator k : ℂ)) * phase ((2 * (k : ℝ) + 3) * t) *
          multiplier ((2 * k + 3 : ℕ) : ℤ) α by ring, he]
    unfold supportTerm
    rw [hk]
    ring
  unfold responseMode
  rw [hmode]
  simp

theorem response_hasSum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t α : ℝ) :
    HasSum (responseMode K t α) (response K t α) :=
  (response_support_hasSum K hw t α).congr_fun (responseMode_eq K hw t α)

theorem response_eq_oscillation_difference (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (t α : ℝ) :
    response K t α = AspectComparison.oscillation K α t -
      AspectComparison.oscillation heptagonBody α t := by
  rw [AspectComparison.oscillation, AspectComparison.oscillation,
    ← SevenPointConvolution.triangleOscillation_eq K hw,
    ← SevenPointConvolution.triangleOscillation_eq heptagonBody reuleauxHeptagon_constantWidth]
  unfold response supportDifference SevenPointConvolution.triangleOscillation centeredSupport
  ring

theorem normalized_norm_sq (v : ℂ) {d : ℝ} (hd : 0 < d) :
    ‖(1 / Real.sqrt d) • v‖ ^ 2 = ‖v‖ ^ 2 / d := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt hd.le]
  ring

def energyVector (K : ConvexBody) (k : ℕ) : ℂ :=
  (1 / Real.sqrt (denominator k)) • conj (curvatureMode K k)

def responseVector (t α : ℝ) (k : ℕ) : ℂ :=
  (1 / Real.sqrt (denominator k)) •
    (-phase ((2 * (k : ℝ) + 3) * t) * multiplier ((2 * k + 3 : ℕ) : ℤ) α)

theorem energyVector_norm (K : ConvexBody) (k : ℕ) :
    ‖energyVector K k‖ ^ 2 = ‖curvatureMode K k‖ ^ 2 / denominator k := by
  rw [energyVector, normalized_norm_sq _ (denominator_pos k), Complex.norm_conj]

theorem responseVector_norm (t α : ℝ) (k : ℕ) :
    ‖responseVector t α k‖ ^ 2 =
      ‖multiplier ((2 * k + 3 : ℕ) : ℤ) α‖ ^ 2 / denominator k := by
  rw [responseVector, normalized_norm_sq _ (denominator_pos k), norm_mul, norm_neg,
    ResidualRecovery.phase_norm, one_mul]

theorem responseVector_inner (K : ConvexBody) (t α : ℝ) (k : ℕ) :
    inner ℝ (energyVector K k) (responseVector t α k) = responseMode K t α k := by
  have hs : (Real.sqrt (denominator k)) ^ 2 = denominator k :=
    Real.sq_sqrt (denominator_pos k).le
  have hspos := Real.sqrt_pos.mpr (denominator_pos k)
  have he : inner ℝ (conj (curvatureMode K k))
      (-phase ((2 * (k : ℝ) + 3) * t) * multiplier ((2 * k + 3 : ℕ) : ℤ) α) =
      (-curvatureMode K k * phase ((2 * (k : ℝ) + 3) * t) *
        multiplier ((2 * k + 3 : ℕ) : ℤ) α).re := by
    rw [Complex.inner, show conj (conj (curvatureMode K k)) = curvatureMode K k by simp]
    congr 1
    ring
  rw [energyVector, responseVector, real_inner_smul_left, real_inner_smul_right, he]
  unfold responseMode
  rw [Complex.div_ofReal_re]
  field_simp [(denominator_pos k).ne', hspos.ne']
  rw [hs]
  ring

theorem energyVector_hasSum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    HasSum (fun k => ‖energyVector K k‖ ^ 2) (2 * actualEnergy K / Real.pi) := by
  have h := difference_energy_hasSum K hw
  have hE := actualEnergy_support_formula K hw
  have he : -(∫ t in (0 : ℝ)..2 * Real.pi,
      supportDifference K t * curvatureDifference K t) / Real.pi =
      2 * actualEnergy K / Real.pi := by rw [hE]; ring
  rw [he] at h
  exact h.congr_fun (fun k => energyVector_norm K k)

/-- Cauchy–Schwarz bounds the complete series using its multiplier trace. -/
theorem response_sq_le_of_trace (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (t α : ℝ) {B : ℝ}
    (htrace : HasSum (fun k : ℕ => ‖multiplier ((2 * k + 3 : ℕ) : ℤ) α‖ ^ 2 /
      denominator k) B) :
    response K t α ^ 2 ≤ (2 * actualEnergy K / Real.pi) * B := by
  have ha := energyVector_hasSum K hw
  have hb : HasSum (fun k => ‖responseVector t α k‖ ^ 2) B :=
    htrace.congr_fun (responseVector_norm t α)
  have hc : HasSum (fun k => inner ℝ (energyVector K k) (responseVector t α k))
      (response K t α) := (response_hasSum K hw t α).congr_fun (responseVector_inner K t α)
  have h := SpectralEnvelope.series_inner_sq_le (energyVector K) (responseVector t α)
    ha.summable hb.summable hc.summable
  rw [ha.tsum_eq, hb.tsum_eq, hc.tsum_eq] at h
  exact h

theorem multiplier_norm_sq (n : ℤ) (α : ℝ) :
    ‖multiplier n α‖ ^ 2 = 2 - 2 * Real.cos α * Real.cos ((n : ℝ) * α) -
      2 * Real.sin α * Real.cos ((n : ℝ) * (Real.pi / 2 - α)) +
      2 * Real.cos α * Real.sin α * Real.cos ((n : ℝ) * (Real.pi / 2)) := by
  have hu := Real.cos_sq_add_sin_sq ((n : ℝ) * α)
  have hv := congrArg (fun x : ℝ => Real.sin α ^ 2 * x)
    (Real.cos_sq_add_sin_sq ((n : ℝ) * (Real.pi / 2)))
  have ha := Real.cos_sq_add_sin_sq α
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [multiplier, phase, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero, zero_add, mul_sub, Real.cos_sub]
  nlinarith only [hu, hv, ha]

theorem trace_of_kernel {α : ℝ}
    (hzero : HasSum (fun k : ℕ => 1 / denominator k) (1 / 4 : ℝ))
    (hα : HasSum (fun k : ℕ => Real.cos ((2 * (k : ℝ) + 3) * α) / denominator k)
      ((Real.cos α + (2 * α - Real.pi) * Real.sin α) / 4))
    (hβ : HasSum (fun k : ℕ => Real.cos ((2 * (k : ℝ) + 3) * (Real.pi / 2 - α)) /
      denominator k) ((Real.sin α - 2 * α * Real.cos α) / 4))
    (hmid : HasSum (fun k : ℕ => Real.cos ((2 * (k : ℝ) + 3) * (Real.pi / 2)) /
      denominator k) 0) :
    HasSum (fun k : ℕ => ‖multiplier ((2 * k + 3 : ℕ) : ℤ) α‖ ^ 2 / denominator k)
      (Real.pi * Real.sin (2 * α) / 4) := by
  convert (((hzero.mul_left 2).sub (hα.mul_left (2 * Real.cos α))).sub
    (hβ.mul_left (2 * Real.sin α))).add (hmid.mul_left (2 * Real.cos α * Real.sin α)) using 1
  · funext k
    rw [multiplier_norm_sq]
    have hk : (((2 * k + 3 : ℕ) : ℤ) : ℝ) = 2 * (k : ℝ) + 3 := by
      rw [Int.cast_natCast]
      push_cast <;> rfl
    rw [hk]
    ring
  · rw [Real.sin_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq α]

theorem amplitude_distance_le (K J : ConvexBody)
    (hK : HasConstantWidth K.carrier 1) (hJ : HasConstantWidth J.carrier 1)
    (α : ℝ) {b : ℝ}
    (hb : ∀ t, |AspectComparison.oscillation K α t - AspectComparison.oscillation J α t| ≤ b) :
    |AspectComparison.amplitude K α - AspectComparison.amplitude J α| ≤ b := by
  obtain ⟨t, ht⟩ := (AspectComparison.amplitude_spec K hK α).2
  obtain ⟨u, hu⟩ := (AspectComparison.amplitude_spec J hJ α).2
  have h₁ := abs_sub_abs_le_abs_sub (AspectComparison.oscillation K α t)
    (AspectComparison.oscillation J α t)
  have h₂ := abs_sub_abs_le_abs_sub (AspectComparison.oscillation J α u)
    (AspectComparison.oscillation K α u)
  rw [abs_sub_comm] at h₂
  have htJ := (AspectComparison.amplitude_spec J hJ α).1 t
  have huK := (AspectComparison.amplitude_spec K hK α).1 u
  apply abs_le.mpr
  constructor <;> linarith [hb t, hb u]

theorem max_distance_le {a b c d r : ℝ} (h₁ : |a - c| ≤ r) (h₂ : |b - d| ≤ r) :
    |max a b - max c d| ≤ r := by
  obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l, h₂u⟩ := abs_le.mp h₂
  have hu : max a b ≤ max c d + r := by
    apply max_le <;> linarith [le_max_left c d, le_max_right c d]
  have hl : max c d ≤ max a b + r := by
    apply max_le <;> linarith [le_max_left a b, le_max_right a b]
  apply abs_le.mpr
  constructor <;> linarith

/-- The full multiplier trace, evaluated by the actual odd Green series. -/
theorem multiplier_trace {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    HasSum (fun k : ℕ => ‖multiplier ((2 * k + 3 : ℕ) : ℤ) α‖ ^ 2 / denominator k)
      (Real.pi * Real.sin (2 * α) / 4) := by
  apply trace_of_kernel
  · simpa only [denominator, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using OddGreen.zero_hasSum
  · simpa only [denominator, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      OddGreen.cell_hasSum (show α ∈ Icc 0 Real.pi by constructor <;> linarith [hα.1, hα.2, Real.pi_pos])
  · have h := OddGreen.cell_hasSum (show Real.pi / 2 - α ∈ Icc 0 Real.pi by
      constructor <;> linarith [hα.1, hα.2, Real.pi_pos])
    convert h using 1
    · funext k
      simp only [denominator, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      ring
  · have h := OddGreen.cell_hasSum (show Real.pi / 2 ∈ Icc 0 Real.pi by
      constructor <;> linarith [Real.pi_pos])
    simpa [denominator, show 2 * (Real.pi / 2) - Real.pi = 0 by ring] using h

/-- Sharp response bound for every orientation and every acute aspect. -/
theorem response_sq_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) (t : ℝ) :
    response K t α ^ 2 ≤ (Real.sin (2 * α) / 2) * actualEnergy K := by
  have h := response_sq_le_of_trace K hw t α (multiplier_trace hα)
  have he : (2 * actualEnergy K / Real.pi) * (Real.pi * Real.sin (2 * α) / 4) =
      (Real.sin (2 * α) / 2) * actualEnergy K := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  simpa only [he] using h

theorem oscillation_distance_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) (t : ℝ) :
    |AspectComparison.oscillation K α t - AspectComparison.oscillation heptagonBody α t| ≤
      Real.sqrt ((Real.sin (2 * α) / 2) * actualEnergy K) := by
  have hS : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
  have hB : 0 ≤ (Real.sin (2 * α) / 2) * actualEnergy K :=
    mul_nonneg (by positivity) (actualEnergy_nonneg K)
  rw [← response_eq_oscillation_difference K hw]
  apply Analytic.le_of_sq_le_sq_right (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt hB]
  exact response_sq_le K hw hα t

theorem reflected_amplitude_distance (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    |AspectComparison.reflectedAmplitude K α - AspectComparison.reflectedAmplitude heptagonBody α| ≤
      Real.sqrt ((Real.sin (2 * α) / 2) * actualEnergy K) := by
  have ha := amplitude_distance_le K heptagonBody hw reuleauxHeptagon_constantWidth α
    (oscillation_distance_le K hw hα)
  have hb := amplitude_distance_le K heptagonBody hw reuleauxHeptagon_constantWidth
    (Real.pi / 2 - α) (oscillation_distance_le K hw (AspectComparison.complement_acute hα))
  rw [AspectComparison.sine_double_complement] at hb
  exact max_distance_le ha hb

theorem reflected_amplitude_sq_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    (AspectComparison.reflectedAmplitude K α - AspectComparison.reflectedAmplitude heptagonBody α) ^ 2 ≤
      (Real.sin (2 * α) / 2) * actualEnergy K := by
  have h := reflected_amplitude_distance K hw hα
  have hS : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
  have hB : 0 ≤ (Real.sin (2 * α) / 2) * actualEnergy K :=
    mul_nonneg (by positivity) (actualEnergy_nonneg K)
  have hsq := Real.sq_sqrt hB
  have habs := abs_nonneg (AspectComparison.reflectedAmplitude K α -
    AspectComparison.reflectedAmplitude heptagonBody α)
  nlinarith [sq_abs (AspectComparison.reflectedAmplitude K α -
    AspectComparison.reflectedAmplitude heptagonBody α), Real.sqrt_nonneg
      ((Real.sin (2 * α) / 2) * actualEnergy K)]

theorem isosceles_oscillation_eq (K : ConvexBody) (t : ℝ) :
    isoscelesOscillation K t = Real.sqrt 2 * AspectComparison.oscillation K (Real.pi / 4) t := by
  have hmean : SupportModel.legMean = Real.sqrt 2 * SupportModel.numeratorMean (Real.pi / 4) := by
    unfold SupportModel.legMean SupportModel.numeratorMean
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold isoscelesOscillation AspectComparison.oscillation SupportModel.numeratorOscillation
  rw [isoscelesLeg_eq_sqrt_two_numerator, SupportTriangles.numerator_eq_supportModel, hmean]
  unfold angularSupport
  ring

theorem isosceles_amplitude_eq (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    isoscelesAmplitude K = Real.sqrt 2 * AspectComparison.amplitude K (Real.pi / 4) := by
  obtain ⟨t, ht⟩ := (isoscelesAmplitude_spec K hw).2
  obtain ⟨u, hu⟩ := (AspectComparison.amplitude_spec K hw (Real.pi / 4)).2
  have ht' := mul_le_mul_of_nonneg_left
    ((AspectComparison.amplitude_spec K hw (Real.pi / 4)).1 t) (Real.sqrt_nonneg 2)
  have hu' := (isoscelesAmplitude_spec K hw).1 u
  rw [isosceles_oscillation_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at ht hu'
  rw [hu] at hu'
  exact le_antisymm (by linarith only [ht, ht']) hu'

/-- The sharp isosceles amplitude perturbation is bounded by the full energy. -/
theorem isosceles_amplitude_sq_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    (isoscelesAmplitude K - heptagonIsoscelesOscillation) ^ 2 ≤ actualEnergy K := by
  have h := reflected_amplitude_sq_le K hw
    (show Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) by constructor <;> linarith [Real.pi_pos])
  simp only [AspectComparison.reflectedAmplitude,
    show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, max_self,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h
  rw [← heptagon_isoscelesAmplitude, isosceles_amplitude_eq K hw,
    isosceles_amplitude_eq heptagonBody reuleauxHeptagon_constantWidth, ← mul_sub,
    mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith

end Linderholm.QuadraticTriangleResponse
