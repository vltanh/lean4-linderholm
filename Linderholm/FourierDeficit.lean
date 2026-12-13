/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.RealFourierTools
public import Linderholm.SupportArea
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The actual odd Fourier area deficit

The means, parity, and differential coefficient relation of the support and
curvature give the infinite weighted Lebesgue area deficit by polarized Parseval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace Linderholm

def centeredSupport (K : ConvexBody) (w t : ℝ) : ℝ := angularSupport K t - w / 2

theorem angularSupport_abs_le (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    |angularSupport K t| ≤ w + ‖angularSupportPoint K 0‖ := by
  rw [← angularSupportPoint_inner K t]
  exact (abs_real_inner_le_norm _ _).trans
    (by simpa only [normal_norm, mul_one] using angularSupportPoint_norm_le K hw t)

theorem centeredSupport_continuous (K : ConvexBody) (w : ℝ) :
    Continuous (centeredSupport K w) :=
  (angularSupport_continuous K).sub continuous_const

theorem centeredSupport_periodic (K : ConvexBody) (w : ℝ) :
    Function.Periodic (centeredSupport K w) (2 * Real.pi) := by
  intro t
  simp only [centeredSupport, angularSupport_periodic K t]

theorem centeredSupport_abs_le (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    |centeredSupport K w t| ≤ w + ‖angularSupportPoint K 0‖ + |w / 2| := by
  have h : |centeredSupport K w t| ≤ |angularSupport K t| + |w / 2| := by
    simpa only [centeredSupport, Real.norm_eq_abs] using
      norm_sub_le (angularSupport K t) (w / 2)
  exact h.trans (add_le_add (angularSupport_abs_le K hw t) le_rfl)

theorem centeredSupport_antipodal (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (t : ℝ) :
    centeredSupport K w (t + Real.pi) = -centeredSupport K w t := by
  have h := angularSupport_antipodal K hw t
  unfold centeredSupport
  linarith

theorem centeredCurvature_antipodal_ae (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    ∀ᵐ t : ℝ, centeredCurvature K w (t + Real.pi) = -centeredCurvature K w t := by
  filter_upwards [curvatureDensity_antipodal_ae K hw] with t ht
  unfold centeredCurvature
  linarith

theorem integral_centeredSupport_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    (∫ t in (0 : ℝ)..2 * Real.pi, centeredSupport K w t) = 0 :=
  RealFourier.integral_zero_of_ae_antipodal
    ((centeredSupport_continuous K w).intervalIntegrable 0 Real.pi)
    ((centeredSupport_continuous K w).intervalIntegrable Real.pi (2 * Real.pi))
    (Filter.Eventually.of_forall (centeredSupport_antipodal K hw))

theorem integral_centeredCurvature_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    (∫ t in (0 : ℝ)..2 * Real.pi, centeredCurvature K w t) = 0 :=
  RealFourier.integral_zero_of_ae_antipodal
    (RealFourier.bounded_intervalIntegrable (centeredCurvature_measurable K w)
      (centeredCurvature_abs_le K hw) 0 Real.pi)
    (RealFourier.bounded_intervalIntegrable (centeredCurvature_measurable K w)
      (centeredCurvature_abs_le K hw) Real.pi (2 * Real.pi))
    (centeredCurvature_antipodal_ae K hw)

/-- The deficit uses actual planar Lebesgue area. -/
def areaDeficit (K : ConvexBody) (w : ℝ) : ℝ := Real.pi * w ^ 2 / 4 - K.area

theorem areaDeficit_eq_centered_product (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    areaDeficit K w = -(1 / 2 : ℝ) *
      ∫ t in (0 : ℝ)..2 * Real.pi, centeredSupport K w t * centeredCurvature K w t := by
  have hiS : IntervalIntegrable (centeredSupport K w) volume 0 (2 * Real.pi) :=
    (centeredSupport_continuous K w).intervalIntegrable _ _
  have hiR := RealFourier.bounded_intervalIntegrable
    (centeredCurvature_measurable K w) (centeredCurvature_abs_le K hw) 0 (2 * Real.pi)
  have hiP := hiR.continuousOn_mul (centeredSupport_continuous K w).continuousOn
  have he : (fun t : ℝ => angularSupport K t * curvatureDensity K t) =
      fun t => centeredSupport K w t * centeredCurvature K w t +
        (w / 2) * centeredSupport K w t + (w / 2) * centeredCurvature K w t + w ^ 2 / 4 := by
    funext t
    unfold centeredSupport centeredCurvature
    ring
  have hint : (∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * curvatureDensity K t) =
      (∫ t in (0 : ℝ)..2 * Real.pi, centeredSupport K w t * centeredCurvature K w t) +
        Real.pi * w ^ 2 / 2 := by
    rw [he, intervalIntegral.integral_add
      ((hiP.add (hiS.const_mul _)).add (hiR.const_mul _)) (by simp),
      intervalIntegral.integral_add (hiP.add (hiS.const_mul _)) (hiR.const_mul _),
      intervalIntegral.integral_add hiP (hiS.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_centeredSupport_zero K hw, integral_centeredCurvature_zero K hw,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  unfold areaDeficit
  rw [area_eq_half_integral_support_curvature K hw, hint]
  ring

namespace RealFourier

def coefficientEnergy (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  cosCoefficient f n ^ 2 + sinCoefficient f n ^ 2

theorem coefficientEnergy_nonneg (f : ℝ → ℝ) (n : ℕ) : 0 ≤ coefficientEnergy f n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem centered_curvature_coefficient (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (n : ℕ) :
    complexCoefficient (centeredCurvature K w) (n : ℤ) =
      (1 - (n : ℝ) ^ 2) • complexCoefficient (centeredSupport K w) (n : ℤ) := by
  have hρ : ∀ t, |curvatureDensity K t| ≤ w := by
    intro t
    rw [abs_of_nonneg (curvatureDensity_bounds K hw t).1]
    exact (curvatureDensity_bounds K hw t).2
  have hbase : complexCoefficient (curvatureDensity K) (n : ℤ) =
      (1 - (n : ℝ) ^ 2) • complexCoefficient (angularSupport K) (n : ℤ) := by
    rw [complexCoefficient_nat (curvatureDensity_measurable K) hρ,
      complexCoefficient_nat (angularSupport_continuous K).measurable (angularSupport_abs_le K hw),
      curvature_cosCoefficient K hw, curvature_sinCoefficient K hw]
    simp only [Complex.real_smul]
    push_cast
    ring
  change complexCoefficient (fun t => curvatureDensity K t - w / 2) (n : ℤ) =
    (1 - (n : ℝ) ^ 2) • complexCoefficient (fun t => angularSupport K t - w / 2) (n : ℤ)
  rw [complexCoefficient_sub (curvatureDensity_measurable K) hρ measurable_const
      (fun _ => le_refl |w / 2|),
    complexCoefficient_sub (angularSupport_continuous K).measurable (angularSupport_abs_le K hw)
      measurable_const (fun _ => le_refl |w / 2|), hbase, complexCoefficient_const]
  by_cases hn : n = 0
  · subst n
    simp
  · simp [hn]

theorem centered_curvature_first_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    complexCoefficient (centeredCurvature K w) 1 = 0 := by
  simpa using centered_curvature_coefficient K hw 1

theorem centered_curvature_coefficient_int (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (n : ℤ) :
    complexCoefficient (centeredCurvature K w) n =
      (1 - (n : ℝ) ^ 2) • complexCoefficient (centeredSupport K w) n := by
  cases n with
  | ofNat k =>
      change complexCoefficient (centeredCurvature K w) (k : ℤ) =
        (1 - ((k : ℤ) : ℝ) ^ 2) • complexCoefficient (centeredSupport K w) (k : ℤ)
      simpa only [Int.cast_natCast] using centered_curvature_coefficient K hw k
  | negSucc k =>
      have he : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
      have h := congrArg conj (centered_curvature_coefficient K hw (k + 1))
      simpa only [he, complexCoefficient_neg_index, Int.cast_neg, Int.cast_natCast,
        neg_sq, Complex.real_smul, map_mul, Complex.conj_ofReal] using h

theorem centered_curvature_even_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (k : ℕ) :
    complexCoefficient (centeredCurvature K w) ((2 * k : ℕ) : ℤ) = 0 :=
  complexCoefficient_even_zero (centeredCurvature_measurable K w)
    (centeredCurvature_abs_le K hw) (centeredCurvature_antipodal_ae K hw) k

theorem centered_curvature_even_int_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (k : ℤ) :
    complexCoefficient (centeredCurvature K w) (2 * k) = 0 := by
  cases k with
  | ofNat k =>
      change complexCoefficient (centeredCurvature K w) (2 * (k : ℤ)) = 0
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using centered_curvature_even_zero K hw k
  | negSucc k =>
      have he : 2 * Int.negSucc k = -((2 * (k + 1) : ℕ) : ℤ) := by omega
      rw [he, complexCoefficient_neg_index, centered_curvature_even_zero K hw]
      simp

theorem curvatureComplexCoefficient_eq (K : ConvexBody) (w : ℝ) (n : ℤ) :
    curvatureComplexCoefficient K w n = complexCoefficient (centeredCurvature K w) n := rfl

theorem centeredSupport_coefficient_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    complexCoefficient (centeredSupport K w) 0 = 0 := by
  rw [complexCoefficient_zero, integral_centeredSupport_zero K hw]
  simp

theorem centeredSupport_even_int_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (n : ℤ) :
    complexCoefficient (centeredSupport K w) (2 * n) = 0 := by
  have hnat (k : ℕ) : complexCoefficient (centeredSupport K w) ((2 * k : ℕ) : ℤ) = 0 :=
    complexCoefficient_even_zero (centeredSupport_continuous K w).measurable
      (centeredSupport_abs_le K hw) (Filter.Eventually.of_forall (centeredSupport_antipodal K hw)) k
  cases n with
  | ofNat k =>
      change complexCoefficient (centeredSupport K w) (2 * (k : ℤ)) = 0
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat k
  | negSucc k =>
      have he : 2 * Int.negSucc k = -((2 * (k + 1) : ℕ) : ℤ) := by omega
      rw [he, complexCoefficient_neg_index, hnat]
      simp

theorem curvature_energy_even_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (k : ℕ) :
    coefficientEnergy (centeredCurvature K w) (2 * k) = 0 := by
  have h := complexCoefficient_nat_norm_sq (centeredCurvature_measurable K w)
    (centeredCurvature_abs_le K hw) (2 * k)
  rw [centered_curvature_even_zero K hw] at h
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  change 0 = coefficientEnergy (centeredCurvature K w) (2 * k) / 4 at h
  linarith

theorem curvature_energy_first_zero (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    coefficientEnergy (centeredCurvature K w) 1 = 0 := by
  have h := complexCoefficient_nat_norm_sq (centeredCurvature_measurable K w)
    (centeredCurvature_abs_le K hw) 1
  simp only [Nat.cast_one, centered_curvature_first_zero K hw, norm_zero,
    zero_pow (by decide : 2 ≠ 0)] at h
  change 0 = coefficientEnergy (centeredCurvature K w) 1 / 4 at h
  linarith

theorem real_inner_conj (z v : ℂ) : inner ℝ (conj z) (conj v) = inner ℝ z v := by
  have h₁ := norm_add_sq_real z v
  have h₂ := norm_add_sq_real (conj z) (conj v)
  rw [← map_add] at h₂
  simp only [Complex.norm_conj] at h₂
  linarith

theorem hasSum_odd_from_three {a : ℕ → ℝ} {S : ℝ} (hs : HasSum a S)
    (heven : ∀ k, a (2 * k) = 0) (hone : a 1 = 0) :
    HasSum (fun k => a (2 * k + 3)) S := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 3) := by
    intro i j hij
    change 2 * i + 3 = 2 * j + 3 at hij
    omega
  apply (hinj.hasSum_iff ?_).mpr hs
  intro n hn
  by_cases hparity : n % 2 = 0
  · have hn' : n = 2 * (n / 2) := by omega
    rw [hn']
    exact heven _
  · by_cases h₁ : n = 1
    · simpa [h₁] using hone
    · exfalso
      apply hn
      refine ⟨(n - 3) / 2, ?_⟩
      change 2 * ((n - 3) / 2) + 3 = n
      omega

/-- Parseval in the real normalization 1/pi, after discarding the actual
vanishing mean, even modes, and first harmonic. -/
theorem curvature_energy_hasSum (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    HasSum (fun k : ℕ => coefficientEnergy (centeredCurvature K w) (2 * k + 3))
      (Real.pi⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, centeredCurvature K w t ^ 2) := by
  have hp := (bounded_parseval (centeredCurvature_measurable K w)
    (centeredCurvature_abs_le K hw)).nat_add_neg
  have hzero : complexCoefficient (centeredCurvature K w) 0 = 0 := by
    simpa using centered_curvature_even_zero K hw 0
  simp only [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hp
  have hnat : HasSum (fun n : ℕ => coefficientEnergy (centeredCurvature K w) n)
      (Real.pi⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, centeredCurvature K w t ^ 2) := by
    convert hp.mul_left 2 using 1
    · funext n
      rw [complexCoefficient_neg_index, Complex.norm_conj,
        complexCoefficient_nat_norm_sq (centeredCurvature_measurable K w)
          (centeredCurvature_abs_le K hw)]
      unfold coefficientEnergy
      ring
    · field_simp [Real.pi_ne_zero]
      <;> ring
  exact hasSum_odd_from_three hnat (curvature_energy_even_zero K hw)
    (curvature_energy_first_zero K hw)

theorem curvature_coefficient_weight_identity (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (n : ℕ) :
    coefficientEnergy (centeredCurvature K w) n / ((n : ℝ) ^ 2 - 1) =
      -4 * inner ℝ (complexCoefficient (centeredSupport K w) (n : ℤ))
        (complexCoefficient (centeredCurvature K w) (n : ℤ)) := by
  have hrel := centered_curvature_coefficient K hw n
  have hnorm := complexCoefficient_nat_norm_sq (centeredCurvature_measurable K w)
    (centeredCurvature_abs_le K hw) n
  change ‖complexCoefficient (centeredCurvature K w) (n : ℤ)‖ ^ 2 =
    coefficientEnergy (centeredCurvature K w) n / 4 at hnorm
  by_cases hn : n = 1
  · subst n
    simp [centered_curvature_first_zero K hw]
  · have hnat : (n : ℝ) ≠ 1 := by exact_mod_cast hn
    have hden : (n : ℝ) ^ 2 - 1 ≠ 0 := by
      have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      intro he
      have : (n : ℝ) = 1 := by nlinarith
      exact hnat this
    have hsq : coefficientEnergy (centeredCurvature K w) n =
        4 * (1 - (n : ℝ) ^ 2) ^ 2 *
          ‖complexCoefficient (centeredSupport K w) (n : ℤ)‖ ^ 2 := by
      rw [hrel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hnorm
      linarith
    rw [hsq, hrel, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hden]
    <;> ring

/-- The complete infinite weighted deficit of the actual body. -/
theorem area_deficit_hasSum (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    HasSum (fun k : ℕ => coefficientEnergy (centeredCurvature K w) (2 * k + 3) /
      (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1)) (2 * areaDeficit K w / Real.pi) := by
  have hp := (bounded_parseval_product (centeredSupport_continuous K w).measurable
    (centeredSupport_abs_le K hw) (centeredCurvature_measurable K w)
    (centeredCurvature_abs_le K hw)).nat_add_neg
  rw [centeredSupport_coefficient_zero K hw, inner_zero_left, add_zero] at hp
  have hnat : HasSum (fun n : ℕ => coefficientEnergy (centeredCurvature K w) n /
      ((n : ℝ) ^ 2 - 1)) (2 * areaDeficit K w / Real.pi) := by
    convert hp.mul_left (-2) using 1
    · funext n
      rw [complexCoefficient_neg_index, complexCoefficient_neg_index, real_inner_conj,
        curvature_coefficient_weight_identity K hw]
      ring
    · rw [areaDeficit_eq_centered_product K hw]
      field_simp [Real.pi_ne_zero]
      <;> ring
  apply hasSum_odd_from_three hnat
  · intro k
    rw [curvature_energy_even_zero K hw, zero_div]
  · rw [curvature_energy_first_zero K hw, zero_div]

theorem area_deficit_eq_series (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    areaDeficit K w = (Real.pi / 2) *
      ∑' k : ℕ, coefficientEnergy (centeredCurvature K w) (2 * k + 3) /
        (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1) := by
  rw [(area_deficit_hasSum K hw).tsum_eq]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem complex_weight_identity (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (n : ℤ) :
    ‖complexCoefficient (centeredCurvature K w) n‖ ^ 2 / ((n : ℝ) ^ 2 - 1) =
      -inner ℝ (complexCoefficient (centeredSupport K w) n)
        (complexCoefficient (centeredCurvature K w) n) := by
  have hnat (k : ℕ) :
      ‖complexCoefficient (centeredCurvature K w) (k : ℤ)‖ ^ 2 / ((k : ℝ) ^ 2 - 1) =
        -inner ℝ (complexCoefficient (centeredSupport K w) (k : ℤ))
          (complexCoefficient (centeredCurvature K w) (k : ℤ)) := by
    rw [complexCoefficient_nat_norm_sq (centeredCurvature_measurable K w)
      (centeredCurvature_abs_le K hw)]
    change (coefficientEnergy (centeredCurvature K w) k / 4) / ((k : ℝ) ^ 2 - 1) = _
    rw [div_right_comm, curvature_coefficient_weight_identity K hw]
    ring
  cases n with
  | ofNat k =>
      change ‖complexCoefficient (centeredCurvature K w) (k : ℤ)‖ ^ 2 /
          (((k : ℤ) : ℝ) ^ 2 - 1) =
        -inner ℝ (complexCoefficient (centeredSupport K w) (k : ℤ))
          (complexCoefficient (centeredCurvature K w) (k : ℤ))
      simpa only [Int.cast_natCast] using hnat k
  | negSucc k =>
      have he : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
      simpa only [he, complexCoefficient_neg_index, Complex.norm_conj, real_inner_conj,
        Int.cast_neg, neg_sq, Int.cast_natCast] using hnat (k + 1)

theorem area_deficit_complex_hasSum (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    HasSum (fun n : ℤ => ‖complexCoefficient (centeredCurvature K w) n‖ ^ 2 /
      ((n : ℝ) ^ 2 - 1)) (areaDeficit K w / Real.pi) := by
  have hp := (bounded_parseval_product (centeredSupport_continuous K w).measurable
    (centeredSupport_abs_le K hw) (centeredCurvature_measurable K w)
    (centeredCurvature_abs_le K hw)).neg
  convert hp using 1
  · funext n
    exact complex_weight_identity K hw n
  · rw [areaDeficit_eq_centered_product K hw]
    field_simp [Real.pi_ne_zero]
    <;> ring

theorem curvature_real_energy_le (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    ∑' k : ℕ, coefficientEnergy (centeredCurvature K w) (2 * k + 3) ≤ w ^ 2 / 2 := by
  rw [(curvature_energy_hasSum K hw).tsum_eq]
  have hi := intervalIntegral.integral_mono
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    (centeredCurvature_sq_intervalIntegrable K hw 0 (2 * Real.pi))
    (show IntervalIntegrable (fun _ : ℝ => w ^ 2 / 4) volume 0 (2 * Real.pi) by simp)
    (centeredCurvature_sq_le K hw)
  have h := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr Real.pi_pos.le)
  have he : Real.pi⁻¹ * (∫ _ in (0 : ℝ)..2 * Real.pi, w ^ 2 / 4) = w ^ 2 / 2 := by
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
    <;> ring
  exact h.trans_eq he

/-- The usual universal deficit bound is a consequence of the actual
infinite Fourier series, including its complete tail. -/
theorem area_deficit_bounds (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    0 ≤ areaDeficit K w ∧ areaDeficit K w ≤ Real.pi * w ^ 2 / 32 := by
  have hden (k : ℕ) : 8 ≤ (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hnonneg (k : ℕ) :
      0 ≤ coefficientEnergy (centeredCurvature K w) (2 * k + 3) /
        (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1) :=
    div_nonneg (coefficientEnergy_nonneg _ _) (by linarith [hden k])
  have hpoint (k : ℕ) :
      coefficientEnergy (centeredCurvature K w) (2 * k + 3) /
          (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1) ≤
        (1 / 8 : ℝ) * coefficientEnergy (centeredCurvature K w) (2 * k + 3) := by
    apply (div_le_iff₀ (by linarith [hden k])).mpr
    nlinarith [mul_nonneg (coefficientEnergy_nonneg (centeredCurvature K w) (2 * k + 3))
      (show 0 ≤ (((2 * k + 3 : ℕ) : ℝ) ^ 2 - 1) - 8 by linarith [hden k])]
  have hs := (curvature_energy_hasSum K hw).mul_left (1 / 8 : ℝ)
  have hle := Summable.tsum_le_tsum hpoint (area_deficit_hasSum K hw).summable hs.summable
  have hsum : (∑' k : ℕ, (1 / 8 : ℝ) *
      coefficientEnergy (centeredCurvature K w) (2 * k + 3)) ≤ w ^ 2 / 16 := by
    rw [tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left (curvature_real_energy_le K hw)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    nlinarith
  rw [area_deficit_eq_series K hw]
  constructor
  · exact mul_nonneg (by positivity) (tsum_nonneg hnonneg)
  · have h := mul_le_mul_of_nonneg_left (hle.trans hsum)
      (show 0 ≤ Real.pi / 2 by positivity)
    nlinarith

end RealFourier
end Linderholm
