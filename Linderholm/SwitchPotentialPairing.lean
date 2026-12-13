/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SwitchMassPotential
public import Linderholm.SwitchMassEnergy
public import Linderholm.LocalMassBounds
public import Linderholm.SwitchQuadrature

/-!
# Pairing the actual curvature perturbation with its mass potential

The infinite Fourier series may be integrated against the actual bounded
measurable perturbation: an explicit summable majorant proves this exchange.
The result identifies the cross term with the genuine switch quadrature
error.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate BigOperators

namespace Linderholm.SwitchPotentialPairing

open RealFourier SwitchPrimitive
open ResidualTrig (phase)

def frequency (k : ℕ) : ℤ := (2 * k + 3 : ℕ)
def denominator (k : ℕ) : ℝ := (2 * (k : ℝ) + 3) ^ 2 - 1
def massNorm (m : Fin 7 → ℝ) : ℝ := (2 / Real.pi) * ∑ j : Fin 7, |m j|
def mode (m : Fin 7 → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (SwitchMass.coefficient m (frequency k) * phase ((frequency k : ℝ) * t)).re / denominator k
def testedMode (K : ConvexBody) (m : Fin 7 → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ActualRecovery.deviation K t * mode m k t

theorem denominator_pos (k : ℕ) : 0 < denominator k := by
  unfold denominator
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem massNorm_nonneg (m : Fin 7 → ℝ) : 0 ≤ massNorm m := by
  unfold massNorm
  positivity

theorem mode_continuous (m : Fin 7 → ℝ) (k : ℕ) : Continuous (mode m k) := by
  unfold mode
  have hp : Continuous (fun t : ℝ => phase ((frequency k : ℝ) * t)) :=
    BlochGreen.phase_continuous.comp (by fun_prop)
  exact (Complex.continuous_re.comp (hp.const_mul _)).div_const _

theorem mode_bound (m : Fin 7 → ℝ) (k : ℕ) (t : ℝ) :
    |mode m k t| ≤ massNorm m / denominator k := by
  have h := Complex.abs_re_le_norm
    (SwitchMass.coefficient m (frequency k) * phase ((frequency k : ℝ) * t))
  rw [norm_mul, ResidualRecovery.phase_norm, mul_one] at h
  unfold mode
  rw [abs_div, abs_of_pos (denominator_pos k)]
  exact div_le_div_of_nonneg_right
    (h.trans (SwitchMass.coefficient_norm_le m (frequency k))) (denominator_pos k).le

theorem testedMode_integrable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (m : Fin 7 → ℝ) (k : ℕ) : IntervalIntegrable (testedMode K m k) volume 0 (2 * Real.pi) :=
  (bounded_intervalIntegrable (ActualRecovery.deviation_measurable K)
    (ActualRecovery.deviation_abs_le K hw) _ _).mul_continuousOn (mode_continuous m k).continuousOn

theorem testedMode_norm_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (m : Fin 7 → ℝ) (k : ℕ) (t : ℝ) :
    ‖testedMode K m k t‖ ≤ massNorm m / denominator k := by
  rw [Real.norm_eq_abs, testedMode, abs_mul]
  exact (mul_le_mul (ActualRecovery.deviation_abs_le K hw t) (mode_bound m k t)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem integral_norm_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (m : Fin 7 → ℝ) (k : ℕ) :
    (∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖testedMode K m k t‖) ≤
      (2 * Real.pi * massNorm m) * (1 / denominator k) := by
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_of_le hp]
  have h := intervalIntegral.integral_mono_on hp (testedMode_integrable K hw m k).norm
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => massNorm m / denominator k)
      volume 0 (2 * Real.pi)) (fun t _ => testedMode_norm_bound K hw m k t)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  convert h using 1 <;> ring

theorem norm_integrals_summable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (m : Fin 7 → ℝ) : Summable (fun k : ℕ =>
      ∫ t in Ioc (0 : ℝ) (2 * Real.pi), ‖testedMode K m k t‖) := by
  have hs : Summable (fun k : ℕ => (2 * Real.pi * massNorm m) * (1 / denominator k)) := by
    simpa only [denominator, FourierPrimitiveEnergy.denominator] using
      FourierPrimitiveEnergy.reciprocal_hasSum.summable.mul_left (2 * Real.pi * massNorm m)
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (integral_norm_bound K hw m) hs

theorem integrated_modes_hasSum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (m : Fin 7 → ℝ) :
    HasSum (fun k : ℕ => ∫ t in (0 : ℝ)..2 * Real.pi, testedMode K m k t)
      (∫ t in (0 : ℝ)..2 * Real.pi, ActualRecovery.deviation K t * SwitchMass.potential m t) := by
  have h := hasSum_integral_of_summable_integral_norm
    (fun k => (testedMode_integrable K hw m k).1) (norm_integrals_summable K hw m)
  have hpoint (t : ℝ) : (∑' k : ℕ, testedMode K m k t) =
      ActualRecovery.deviation K t * SwitchMass.potential m t := by
    have hs := (SwitchMass.potential_hasSum m t).mul_left (ActualRecovery.deviation K t)
    have he : HasSum (fun k => testedMode K m k t)
        (ActualRecovery.deviation K t * SwitchMass.potential m t) := by
      convert hs using 1
      funext k
      simp only [testedMode, mode, frequency, denominator]
      have hk : (((2 * k + 3 : ℕ) : ℤ) : ℝ) = ((2 * k + 3 : ℕ) : ℝ) := Int.cast_natCast _
      rw [hk]
      push_cast <;> rfl
    exact he.tsum_eq
  simp_rw [hpoint] at h
  simpa only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] using h

theorem positive_phase_integral (K : ConvexBody) (n : ℤ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, (ActualRecovery.deviation K t : ℂ) * phase ((n : ℝ) * t)) =
      (Real.pi : ℂ) * conj (FourierPrimitiveEnergy.harmonic (ActualRecovery.deviation K) n) := by
  have h := SupportFourier.kernel_integral_eq (ActualRecovery.deviation K) (-n)
  simp only [SupportFourier.kernel_eq_phase, Int.cast_neg, neg_neg,
    complexCoefficient_neg_index] at h
  have he (t : ℝ) : (ActualRecovery.deviation K t : ℂ) * phase ((n : ℝ) * t) =
      phase ((n : ℝ) * t) * (ActualRecovery.deviation K t : ℂ) := mul_comm _ _
  simp_rw [he]
  rw [h]
  unfold FourierPrimitiveEnergy.harmonic
  simp only [map_mul, map_ofNat]
  ring

theorem tested_mode_integral (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (m : Fin 7 → ℝ) (k : ℕ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, testedMode K m k t) =
      Real.pi * inner ℝ (FourierPrimitiveEnergy.harmonic (ActualRecovery.deviation K) (frequency k))
        (SwitchMass.coefficient m (frequency k)) / denominator k := by
  let z := SwitchMass.coefficient m (frequency k)
  have hp : IntervalIntegrable (fun t => (ActualRecovery.deviation K t : ℂ) *
      phase ((frequency k : ℝ) * t)) volume 0 (2 * Real.pi) :=
    (SwitchQuadrature.deviation_integrable K hw _ _).mul_continuousOn
      ((BlochGreen.phase_continuous.comp (by fun_prop)).continuousOn)
  have hre := PrimitiveRamp.intervalIntegral_re (hp.const_mul z)
  rw [intervalIntegral.integral_const_mul, positive_phase_integral K] at hre
  have he (t : ℝ) : (z * ((ActualRecovery.deviation K t : ℂ) *
      phase ((frequency k : ℝ) * t))).re =
      ActualRecovery.deviation K t * (z * phase ((frequency k : ℝ) * t)).re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [he] at hre
  unfold testedMode mode
  simp_rw [← mul_div_assoc]
  rw [intervalIntegral.integral_div, ← hre, Complex.inner]
  change (z * ((Real.pi : ℂ) * conj
    (FourierPrimitiveEnergy.harmonic (ActualRecovery.deviation K) (frequency k)))).re / denominator k = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Parseval pairing with the actual finite-convolution mass potential. -/
theorem pairing_hasSum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (m : Fin 7 → ℝ) :
    HasSum (fun k : ℕ => Real.pi *
      inner ℝ (FourierPrimitiveEnergy.harmonic (ActualRecovery.deviation K) (frequency k))
        (SwitchMass.coefficient m (frequency k)) / denominator k)
      (∫ t in (0 : ℝ)..2 * Real.pi, ActualRecovery.deviation K t * SwitchMass.potential m t) := by
  simpa only [tested_mode_integral K hw m] using integrated_modes_hasSum K hw m

theorem kernel_antipodal (t : ℝ) : OddGreen.kernel (t + Real.pi) = -OddGreen.kernel t := by
  have h := OddGreen.complexValue_add_int_pi t 1
  norm_num only [Int.cast_one, one_mul] at h
  rw [OddGreen.phase_pi, neg_one_mul] at h
  unfold OddGreen.kernel OddGreen.value
  rw [h, Complex.neg_re]
  ring

theorem potential_antipodal (m : Fin 7 → ℝ) (t : ℝ) :
    SwitchMass.potential m (t + Real.pi) = -SwitchMass.potential m t := by
  unfold SwitchMass.potential
  simp only [show ∀ j : Fin 7, t + Real.pi - switch j.val =
    (t - switch j.val) + Real.pi by intro j; ring, kernel_antipodal,
    mul_neg, Finset.sum_neg_distrib]

theorem full_mass_pairing (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    (∑ j ∈ Finset.range 14, mass K j * SwitchMass.potential (SwitchMass.bodyMasses K) (switch j)) =
      2 * SwitchMass.energy (SwitchMass.bodyMasses K) := by
  have hp (j : ℕ) : switch (j + 7) = switch j + Real.pi := by
    unfold switch heptagonP
    push_cast
    ring
  rw [sum_fourteen_eq_twice_seven (fun j => mass K j *
    SwitchMass.potential (SwitchMass.bodyMasses K) (switch j)) (fun j => by
      rw [mass_antipodal K hw, hp, potential_antipodal]
      ring), ← Fin.sum_univ_eq_sum_range, SwitchMass.energy_eq_pairing]
  rfl

theorem square_polarization (z r : ℂ) :
    ‖z + r‖ ^ 2 + ‖z‖ ^ 2 - ‖r‖ ^ 2 = 2 * inner ℝ (z + r) z := by
  rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm r z]
  ring

/-- The actual potential pairing is the polarization of the three complete
energies. No formal distribution is substituted for the original density. -/
theorem actual_pairing_identity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      ActualRecovery.deviation K t * SwitchMass.potential (SwitchMass.bodyMasses K) t) =
      CurvaturePerturbationEnergy.actualEnergy K + SwitchMass.energy (SwitchMass.bodyMasses K) -
        residualEnergy K := by
  have ha : HasSum (fun k : ℕ => (Real.pi / 2) *
      (‖FourierPrimitiveEnergy.harmonic (ActualRecovery.deviation K) (frequency k)‖ ^ 2 /
        denominator k)) (CurvaturePerturbationEnergy.actualEnergy K) := by
    convert (CurvaturePerturbationEnergy.actual_energy_hasSum K hw).mul_left (Real.pi / 2) using 1
    · rfl
    · field_simp [Real.pi_ne_zero]
      <;> ring
  have hm : HasSum (fun k : ℕ => (Real.pi / 2) *
      (‖SwitchMass.coefficient (SwitchMass.bodyMasses K) (frequency k)‖ ^ 2 / denominator k))
      (SwitchMass.energy (SwitchMass.bodyMasses K)) := by
    have h := SwitchMass.energy_hasSum (SwitchMass.bodyMasses K)
    rw [← SwitchMass.energy_eq_pairing] at h
    simpa only [frequency, denominator, SwitchMass.amplitude, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat] using h
  have he : HasSum (fun k : ℕ => (Real.pi / 2) *
      (‖residualCoefficient K (frequency k)‖ ^ 2 / denominator k)) (residualEnergy K) := by
    rw [residual_energy_eq]
    exact (residual_energy_terms_summable K hw).hasSum.mul_left (Real.pi / 2)
  have hs := (ha.add hm).sub he
  have hp : HasSum (fun k : ℕ => Real.pi *
      inner ℝ (FourierPrimitiveEnergy.harmonic (ActualRecovery.deviation K) (frequency k))
        (SwitchMass.coefficient (SwitchMass.bodyMasses K) (frequency k)) / denominator k)
      (CurvaturePerturbationEnergy.actualEnergy K + SwitchMass.energy (SwitchMass.bodyMasses K) -
        residualEnergy K) := by
    apply hs.congr_fun
    intro k
    have ho : Odd (frequency k) := by
      use (k : ℤ) + 1
      unfold frequency
      push_cast
      ring
    have hsplit := actual_harmonic_split K hw (frequency k) ho
    change FourierPrimitiveEnergy.harmonic (ActualRecovery.deviation K) (frequency k) =
      SwitchMass.coefficient (SwitchMass.bodyMasses K) (frequency k) +
        residualCoefficient K (frequency k) at hsplit
    have hsq := square_polarization
      (SwitchMass.coefficient (SwitchMass.bodyMasses K) (frequency k)) (residualCoefficient K (frequency k))
    rw [← hsplit] at hsq
    calc
      _ = (Real.pi / 2) * (2 * inner ℝ
        (FourierPrimitiveEnergy.harmonic (ActualRecovery.deviation K) (frequency k))
        (SwitchMass.coefficient (SwitchMass.bodyMasses K) (frequency k))) / denominator k := by ring
      _ = (Real.pi / 2) *
        (‖FourierPrimitiveEnergy.harmonic (ActualRecovery.deviation K) (frequency k)‖ ^ 2 +
          ‖SwitchMass.coefficient (SwitchMass.bodyMasses K) (frequency k)‖ ^ 2 -
          ‖residualCoefficient K (frequency k)‖ ^ 2) / denominator k := by rw [← hsq]
      _ = _ := by ring
  exact (pairing_hasSum K hw (SwitchMass.bodyMasses K)).unique hp

def potentialSlope (K : ConvexBody) : ℝ :=
  (Real.pi / 2) * SwitchMass.amplitude (SwitchMass.bodyMasses K) 1 +
    (21 / 50) * SwitchMass.amplitude (SwitchMass.bodyMasses K) 3 +
    (27 / 100) * SwitchMass.amplitude (SwitchMass.bodyMasses K) 5 +
    (3 / 25) * SwitchMass.amplitude (SwitchMass.bodyMasses K) 7

theorem potentialSlope_nonneg (K : ConvexBody) : 0 ≤ potentialSlope K := by
  unfold potentialSlope SwitchMass.amplitude
  positivity

/-- The complete actual cross-energy term is controlled by the actual
switch moment and the proved global mass-potential Lipschitz constant. -/
theorem cross_energy_bound (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    |CurvaturePerturbationEnergy.actualEnergy K - SwitchMass.energy (SwitchMass.bodyMasses K) -
      residualEnergy K| ≤ potentialSlope K * localMoment K := by
  have h := SwitchQuadrature.real_error_bound K hw (potentialSlope_nonneg K)
    (SwitchMass.potential_difference_le (SwitchMass.bodyMasses K))
  rw [full_mass_pairing K hw, actual_pairing_identity K hw] at h
  convert h using 1
  congr 1
  ring

theorem actual_energy_upper (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    CurvaturePerturbationEnergy.actualEnergy K ≤ SwitchMass.energy (SwitchMass.bodyMasses K) +
      residualEnergy K + potentialSlope K * localMoment K := by
  have h := (abs_le.mp (cross_energy_bound K hw)).2
  linarith

end Linderholm.SwitchPotentialPairing
