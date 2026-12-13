/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.ZeroDefectRigidity
public import Linderholm.FourierDeficit

/-!
# Actual quadratic curvature perturbation energy

The energy is the complete positive odd Fourier series. The actual
perturbation is the curvature difference from the reference heptagon.
Its geometric meaning is derived from the actual support-area identity.

-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace Linderholm.CurvaturePerturbationEnergy

open RealFourier

def energy (f : ℝ → ℝ) : ℝ := (Real.pi / 2) *
  ∑' k : ℕ, ‖2 * complexCoefficient f ((2 * k + 3 : ℕ) : ℤ)‖ ^ 2 /
    ((2 * (k : ℝ) + 3) ^ 2 - 1)

def actualEnergy (K : ConvexBody) : ℝ := energy (ActualRecovery.deviation K)

def supportDifference (K : ConvexBody) (t : ℝ) : ℝ :=
  angularSupport K t - angularSupport heptagonBody t

def curvatureDifference (K : ConvexBody) (t : ℝ) : ℝ :=
  curvatureDensity K t - curvatureDensity heptagonBody t

theorem energy_nonneg (f : ℝ → ℝ) : 0 ≤ energy f := by
  apply mul_nonneg (by positivity)
  apply tsum_nonneg
  intro k
  exact div_nonneg (sq_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

theorem actualEnergy_nonneg (K : ConvexBody) : 0 ≤ actualEnergy K := energy_nonneg _

theorem complexCoefficient_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (n : ℤ) :
    complexCoefficient f n = complexCoefficient g n := by
  rw [complexCoefficient_integral, complexCoefficient_integral]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hfg] with t ht _
  rw [ht]

theorem energy_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) : energy f = energy g := by
  unfold energy
  congr 1
  apply tsum_congr
  intro k
  rw [complexCoefficient_congr_ae hfg]

theorem deviation_eq_difference_ae (K : ConvexBody) :
    ActualRecovery.deviation K =ᵐ[volume] curvatureDifference K := by
  filter_upwards [ZeroDefect.heptagon_reference_ae] with t ht
  unfold ActualRecovery.deviation curvatureDifference centeredCurvature at *
  linarith

theorem actualEnergy_eq_difference (K : ConvexBody) :
    actualEnergy K = energy (curvatureDifference K) :=
  energy_congr_ae (deviation_eq_difference_ae K)

theorem supportDifference_continuous (K : ConvexBody) : Continuous (supportDifference K) :=
  (angularSupport_continuous K).sub (angularSupport_continuous heptagonBody)

theorem curvatureDifference_measurable (K : ConvexBody) : Measurable (curvatureDifference K) :=
  (curvatureDensity_measurable K).sub (curvatureDensity_measurable heptagonBody)

theorem supportDifference_abs_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    |supportDifference K t| ≤
      (1 + ‖angularSupportPoint K 0‖) + (1 + ‖angularSupportPoint heptagonBody 0‖) :=
  (abs_sub _ _).trans (add_le_add (angularSupport_abs_le K hw t)
    (angularSupport_abs_le heptagonBody reuleauxHeptagon_constantWidth t))

theorem curvatureDifference_abs_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    |curvatureDifference K t| ≤ 1 := by
  obtain ⟨hK0, hK1⟩ := curvatureDensity_bounds K hw t
  obtain ⟨hH0, hH1⟩ := curvatureDensity_bounds heptagonBody reuleauxHeptagon_constantWidth t
  unfold curvatureDifference
  rw [abs_le]
  constructor <;> linarith

theorem supportDifference_centered (K : ConvexBody) : supportDifference K = fun t =>
    centeredSupport K 1 t - centeredSupport heptagonBody 1 t := by
  funext t
  unfold supportDifference centeredSupport
  ring

theorem curvatureDifference_centered (K : ConvexBody) : curvatureDifference K = fun t =>
    centeredCurvature K 1 t - centeredCurvature heptagonBody 1 t := by
  funext t
  unfold curvatureDifference centeredCurvature
  ring

theorem supportDifference_coefficient (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (n : ℤ) :
    complexCoefficient (supportDifference K) n = complexCoefficient (centeredSupport K 1) n -
      complexCoefficient (centeredSupport heptagonBody 1) n := by
  rw [supportDifference_centered]
  exact complexCoefficient_sub (centeredSupport_continuous K 1).measurable
    (centeredSupport_abs_le K hw) (centeredSupport_continuous heptagonBody 1).measurable
    (centeredSupport_abs_le heptagonBody reuleauxHeptagon_constantWidth) n

theorem curvatureDifference_coefficient (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (n : ℤ) : complexCoefficient (curvatureDifference K) n =
      complexCoefficient (centeredCurvature K 1) n -
        complexCoefficient (centeredCurvature heptagonBody 1) n := by
  rw [curvatureDifference_centered]
  exact complexCoefficient_sub (centeredCurvature_measurable K 1)
    (centeredCurvature_abs_le K hw) (centeredCurvature_measurable heptagonBody 1)
    (centeredCurvature_abs_le heptagonBody reuleauxHeptagon_constantWidth) n

theorem coefficient_relation (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (n : ℤ) :
    complexCoefficient (curvatureDifference K) n =
      (1 - (n : ℝ) ^ 2) • complexCoefficient (supportDifference K) n := by
  rw [curvatureDifference_coefficient K hw, supportDifference_coefficient K hw,
    centered_curvature_coefficient_int K hw,
    centered_curvature_coefficient_int heptagonBody reuleauxHeptagon_constantWidth,
    smul_sub]

theorem curvatureDifference_even (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (n : ℤ) :
    complexCoefficient (curvatureDifference K) (2 * n) = 0 := by
  rw [curvatureDifference_coefficient K hw, centered_curvature_even_int_zero K hw,
    centered_curvature_even_int_zero heptagonBody reuleauxHeptagon_constantWidth, sub_self]

theorem curvatureDifference_first (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    complexCoefficient (curvatureDifference K) 1 = 0 := by
  rw [coefficient_relation K hw]
  norm_num

theorem weighted_term (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (n : ℕ) :
    ‖2 * complexCoefficient (curvatureDifference K) (n : ℤ)‖ ^ 2 / ((n : ℝ) ^ 2 - 1) =
      -4 * inner ℝ (complexCoefficient (supportDifference K) (n : ℤ))
        (complexCoefficient (curvatureDifference K) (n : ℤ)) := by
  by_cases hn : n = 1
  · subst n
    simp [curvatureDifference_first K hw]
  · have hnr : (n : ℝ) ≠ 1 := by exact_mod_cast hn
    have hden : (n : ℝ) ^ 2 - 1 ≠ 0 := by
      intro hd
      apply hnr
      apply (sq_eq_sq₀ (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) ≤ 1)).mp
      nlinarith
    rw [coefficient_relation K hw, norm_mul, norm_smul, Real.norm_eq_abs,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [mul_pow, sq_abs, Int.cast_natCast, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    field_simp [hden]
    <;> ring

theorem difference_energy_hasSum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    HasSum (fun k : ℕ => ‖2 * complexCoefficient (curvatureDifference K)
      ((2 * k + 3 : ℕ) : ℤ)‖ ^ 2 / ((2 * (k : ℝ) + 3) ^ 2 - 1))
      (-(∫ t in (0 : ℝ)..2 * Real.pi, supportDifference K t * curvatureDifference K t) / Real.pi) := by
  have hp := (bounded_parseval_product (supportDifference_continuous K).measurable
    (supportDifference_abs_le K hw) (curvatureDifference_measurable K)
    (curvatureDifference_abs_le K hw)).nat_add_neg
  have hz : complexCoefficient (curvatureDifference K) 0 = 0 := by
    simpa using curvatureDifference_even K hw 0
  rw [hz, inner_zero_right, add_zero] at hp
  have hnat : HasSum (fun n : ℕ =>
      ‖2 * complexCoefficient (curvatureDifference K) (n : ℤ)‖ ^ 2 / ((n : ℝ) ^ 2 - 1))
      (-(∫ t in (0 : ℝ)..2 * Real.pi, supportDifference K t * curvatureDifference K t) / Real.pi) := by
    convert hp.mul_left (-2) using 1
    · funext n
      rw [complexCoefficient_neg_index, complexCoefficient_neg_index, real_inner_conj,
        weighted_term K hw]
      ring
    · field_simp [Real.pi_ne_zero]
      <;> ring
  have hodd := hasSum_odd_from_three hnat (fun k => by
    rw [show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by omega, curvatureDifference_even K hw]
    simp) (by simp [curvatureDifference_first K hw])
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hodd

theorem actualEnergy_support_formula (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    actualEnergy K = -(1 / 2 : ℝ) *
      ∫ t in (0 : ℝ)..2 * Real.pi, supportDifference K t * curvatureDifference K t := by
  rw [actualEnergy_eq_difference, energy, (difference_energy_hasSum K hw).tsum_eq]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem mixed_integrable (K J : ConvexBody) {w : ℝ} (hJ : HasConstantWidth J.carrier w) :
    IntervalIntegrable (fun t => angularSupport K t * curvatureDensity J t)
      volume 0 (2 * Real.pi) :=
  (curvatureDensity_intervalIntegrable J hJ 0 (2 * Real.pi)).continuousOn_mul
    (angularSupport_continuous K).continuousOn

/-- Symmetry of the mixed area pairing follows from the weak support ODE
and two absolutely-continuous integrations by parts. -/
theorem mixed_symmetry (K J : ConvexBody) {v w : ℝ}
    (hK : HasConstantWidth K.carrier v) (hJ : HasConstantWidth J.carrier w) :
    (∫ t in (0 : ℝ)..2 * Real.pi, angularSupport J t * curvatureDensity K t) =
      ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * curvatureDensity J t := by
  have htest := integral_curvature_mul_periodic_test K hK (angularSupport J)
    (angularSupport_absolutelyContinuous J hJ 0 (2 * Real.pi))
    (angularSupport_deriv_absolutelyContinuous J hJ 0 (2 * Real.pi))
    (by simpa only [zero_add] using angularSupport_periodic J 0)
    (by simpa only [zero_add] using angularSupport_deriv_periodic J hJ 0)
  have hi₀ : IntervalIntegrable (fun t => angularSupport K t * angularSupport J t)
      volume 0 (2 * Real.pi) :=
    ((angularSupport_continuous K).mul (angularSupport_continuous J)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable
      (fun t => angularSupport K t * deriv (deriv (angularSupport J)) t)
      volume 0 (2 * Real.pi) :=
    (angularSupport_deriv_absolutelyContinuous J hJ 0 (2 * Real.pi)).intervalIntegrable_deriv.continuousOn_mul (angularSupport_continuous K).continuousOn
  calc
    _ = ∫ t in (0 : ℝ)..2 * Real.pi, curvatureDensity K t * angularSupport J t := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := htest
    _ = ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * curvatureDensity J t := by
      rw [← intervalIntegral.integral_add hi₀ hi₂]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [curvatureDensity_eq_support_add_second_deriv_ae J hJ] with t ht _
      rw [ht]
      ring

def linearVariation (K : ConvexBody) : ℝ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport heptagonBody t * curvatureDifference K t

/-- Exact quadratic area expansion about the actual reference heptagon. -/
theorem area_expansion (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    K.area = heptagonArea + linearVariation K - actualEnergy K := by
  have hKK := mixed_integrable K K hw
  have hKH := mixed_integrable K heptagonBody reuleauxHeptagon_constantWidth
  have hHK := mixed_integrable heptagonBody K hw
  have hHH := mixed_integrable heptagonBody heptagonBody reuleauxHeptagon_constantWidth
  have hexpand : (∫ t in (0 : ℝ)..2 * Real.pi, supportDifference K t * curvatureDifference K t) =
      ((∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * curvatureDensity K t) +
        ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport heptagonBody t * curvatureDensity heptagonBody t) -
      ((∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * curvatureDensity heptagonBody t) +
        ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport heptagonBody t * curvatureDensity K t) := by
    have he : (fun t => supportDifference K t * curvatureDifference K t) =
        fun t => (angularSupport K t * curvatureDensity K t +
          angularSupport heptagonBody t * curvatureDensity heptagonBody t) -
          (angularSupport K t * curvatureDensity heptagonBody t +
            angularSupport heptagonBody t * curvatureDensity K t) := by
      funext t
      unfold supportDifference curvatureDifference
      ring
    rw [he, intervalIntegral.integral_sub (hKK.add hHH) (hKH.add hHK),
      intervalIntegral.integral_add hKK hHH, intervalIntegral.integral_add hKH hHK]
  have hlinear : linearVariation K =
      (∫ t in (0 : ℝ)..2 * Real.pi, angularSupport heptagonBody t * curvatureDensity K t) -
        ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport heptagonBody t * curvatureDensity heptagonBody t := by
    unfold linearVariation curvatureDifference
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hHK hHH
  have hareaK := area_eq_half_integral_support_curvature K hw
  have hareaH := area_eq_half_integral_support_curvature heptagonBody reuleauxHeptagon_constantWidth
  have hHarea : heptagonBody.area = heptagonArea := reuleauxHeptagon_area
  rw [hHarea] at hareaH
  have henergy := actualEnergy_support_formula K hw
  rw [hexpand] at henergy
  have hcross := mixed_symmetry K heptagonBody hw reuleauxHeptagon_constantWidth
  linarith

theorem actual_energy_hasSum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    HasSum (fun k : ℕ => ‖2 * complexCoefficient (ActualRecovery.deviation K)
      ((2 * k + 3 : ℕ) : ℤ)‖ ^ 2 / ((2 * (k : ℝ) + 3) ^ 2 - 1))
      (2 * actualEnergy K / Real.pi) := by
  have h := difference_energy_hasSum K hw
  have he := actualEnergy_support_formula K hw
  have hv : -(∫ t in (0 : ℝ)..2 * Real.pi,
      supportDifference K t * curvatureDifference K t) / Real.pi =
      2 * actualEnergy K / Real.pi := by rw [he]; ring
  rw [hv] at h
  apply h.congr_fun
  intro k
  rw [complexCoefficient_congr_ae (deviation_eq_difference_ae K)]

end Linderholm.CurvaturePerturbationEnergy
