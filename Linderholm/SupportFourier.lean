/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.FourierDeficit
public import Linderholm.BlochGreen

/-!
# Absolute and everywhere Fourier convergence of the actual support

The bounded actual curvature controls every support coefficient beyond the
two translation modes by a summable inverse-square majorant. The continuous
circle lift then gives the Fourier series at every orientation, including
all endpoints used by the finite contact arrays. Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace Linderholm.SupportFourier

open RealFourier
open ResidualTrig (phase)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem support_coefficient_tail_bound (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (k : ℕ) :
    ‖complexCoefficient (centeredSupport K 1) ((k + 2 : ℕ) : ℤ)‖ ≤
      1 / ((k : ℝ) + 1) ^ 2 := by
  have hrel := centered_curvature_coefficient K hw (k + 2)
  have hnorm := congrArg norm hrel
  have hd : ((k : ℝ) + 1) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hdpos : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonpos (show 1 - ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 0 by linarith)] at hnorm
  have hb := complexCoefficient_norm_le (centeredCurvature_abs_le K hw) ((k + 2 : ℕ) : ℤ)
  apply (le_div_iff₀ hdpos).mpr
  have hm := mul_le_mul_of_nonneg_right hd
    (norm_nonneg (complexCoefficient (centeredSupport K 1) ((k + 2 : ℕ) : ℤ)))
  nlinarith

theorem support_coefficients_norm_summable (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    Summable (fun n : ℤ => ‖complexCoefficient (centeredSupport K 1) n‖) := by
  have hp : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by omega))
  have htail : Summable (fun k : ℕ =>
      ‖complexCoefficient (centeredSupport K 1) ((k + 2 : ℕ) : ℤ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (support_coefficient_tail_bound K hw) hp
  have hnat : Summable (fun k : ℕ => ‖complexCoefficient (centeredSupport K 1) (k : ℤ)‖) :=
    (summable_nat_add_iff 2).mp htail
  apply Summable.of_nat_of_neg_add_one hnat
  have hshift := (summable_nat_add_iff 1).mpr hnat
  simpa only [Nat.cast_add, Nat.cast_one, complexCoefficient_neg_index,
    Complex.norm_conj] using hshift

theorem support_coefficients_summable (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    Summable (complexCoefficient (centeredSupport K 1)) :=
  (support_coefficients_norm_summable K hw).of_norm

def circleSupport (K : ConvexBody) : C(AddCircle (2 * Real.pi), ℂ) where
  toFun := AddCircle.liftIoc (2 * Real.pi) 0 (fun t => (centeredSupport K 1 t : ℂ))
  continuous_toFun := AddCircle.liftIoc_zero_continuous
    (by congr 1; simpa only [zero_add] using (centeredSupport_periodic K 1 0).symm)
    (Complex.continuous_ofReal.comp (centeredSupport_continuous K 1)).continuousOn

theorem liftIoc_of_periodic {E : Type*} {f : ℝ → E}
    (hp : Function.Periodic f (2 * Real.pi)) (t : ℝ) :
    AddCircle.liftIoc (2 * Real.pi) 0 f (t : AddCircle (2 * Real.pi)) = f t := by
  have he : AddCircle.liftIoc (2 * Real.pi) 0 f = hp.lift := by
    funext x
    obtain ⟨u, hu, rfl⟩ := by
      simpa only [Set.mem_image] using
        (AddCircle.coe_image_Ioc_eq (2 * Real.pi) 0) ▸ (mem_univ x)
    rw [AddCircle.liftIoc_coe_apply hu, Function.Periodic.lift_coe]
  rw [he, Function.Periodic.lift_coe]

theorem circleSupport_coe (K : ConvexBody) (t : ℝ) :
    circleSupport K (t : AddCircle (2 * Real.pi)) = (centeredSupport K 1 t : ℂ) := by
  change AddCircle.liftIoc (2 * Real.pi) 0 (fun u => (centeredSupport K 1 u : ℂ))
    (t : AddCircle (2 * Real.pi)) = _
  apply liftIoc_of_periodic
  intro u
  change (centeredSupport K 1 (u + 2 * Real.pi) : ℂ) = (centeredSupport K 1 u : ℂ)
  rw [centeredSupport_periodic K 1 u]

theorem circleSupport_coefficient (K : ConvexBody) (n : ℤ) :
    fourierCoeff (circleSupport K) n = complexCoefficient (centeredSupport K 1) n := by
  change fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0
    (fun t => (centeredSupport K 1 t : ℂ))) n = _
  rw [fourierCoeff_liftIoc_eq]
  simp only [complexCoefficient, zero_add]

theorem character_eq_phase (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle (2 * Real.pi)) = phase ((n : ℝ) * t) := by
  rw [fourier_coe_apply, BlochGreen.phase_eq_exp]
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hp]
  <;> ring

theorem kernel_eq_phase (n : ℤ) (t : ℝ) :
    kernel n t = phase (-(n : ℝ) * t) := by
  rw [kernel, BlochGreen.phase_eq_exp]

theorem kernel_integral_eq (f : ℝ → ℝ) (n : ℤ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, kernel n t * (f t : ℂ)) =
      (2 * Real.pi : ℂ) * complexCoefficient f n := by
  rw [complexCoefficient_integral, Complex.real_smul]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hp]

/-- The actual support series converges at every real orientation. The
translation harmonics are retained and cause no regularity exception. -/
theorem support_hasSum (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    HasSum (fun n : ℤ => complexCoefficient (centeredSupport K 1) n * phase ((n : ℝ) * t))
      (centeredSupport K 1 t : ℂ) := by
  have hs : Summable (fourierCoeff (circleSupport K)) := by
    simpa only [funext (circleSupport_coefficient K)] using support_coefficients_summable K hw
  have h := has_pointwise_sum_fourier_series_of_summable hs (t : AddCircle (2 * Real.pi))
  simpa only [circleSupport_coefficient, character_eq_phase, circleSupport_coe, smul_eq_mul] using h

theorem support_series_absolute (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    Summable (fun n : ℤ => ‖complexCoefficient (centeredSupport K 1) n * phase ((n : ℝ) * t)‖) := by
  simpa only [norm_mul, ResidualRecovery.phase_norm, mul_one] using
    support_coefficients_norm_summable K hw

end Linderholm.SupportFourier
