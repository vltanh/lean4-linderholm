/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CurvatureRepresentation

/-!
# Fourier coefficient identities for actual bodies

Two integrations by parts for the actual absolutely continuous support
derivative prove the curvature/support coefficient relation. This does not
assume finite Fourier support or smooth curvature. The Euclidean area bridge
and the infinite Parseval assembly remain separate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Linderholm

/-- The weak support ODE on one complete period, tested against any periodic
function with absolutely continuous first derivative. -/
theorem integral_curvature_mul_periodic_test (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (φ : ℝ → ℝ)
    (hφ : AbsolutelyContinuousOnInterval φ 0 (2 * Real.pi))
    (hdφ : AbsolutelyContinuousOnInterval (deriv φ) 0 (2 * Real.pi))
    (hpφ : φ (2 * Real.pi) = φ 0)
    (hpdφ : deriv φ (2 * Real.pi) = deriv φ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, curvatureDensity K t * φ t) =
      (∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * φ t) +
        ∫ t in (0 : ℝ)..2 * Real.pi,
          angularSupport K t * deriv (deriv φ) t := by
  have hAC := angularSupport_absolutelyContinuous K hw 0 (2 * Real.pi)
  have hdAC := angularSupport_deriv_absolutelyContinuous K hw 0 (2 * Real.pi)
  have hperiod : angularSupport K (2 * Real.pi) = angularSupport K 0 := by
    simpa only [zero_add] using angularSupport_periodic K 0
  have hdperiod : deriv (angularSupport K) (2 * Real.pi) =
      deriv (angularSupport K) 0 := by
    simpa only [zero_add] using angularSupport_deriv_periodic K hw 0
  have hibp₁ := hφ.integral_mul_deriv_eq_deriv_mul hdAC
  rw [hpφ, hdperiod] at hibp₁
  simp only [sub_self, zero_sub] at hibp₁
  have hibp₂ := hdφ.integral_mul_deriv_eq_deriv_mul hAC
  rw [hpdφ, hperiod] at hibp₂
  simp only [sub_self, zero_sub] at hibp₂
  rw [hibp₂, neg_neg] at hibp₁
  have hlink :
      (∫ t in (0 : ℝ)..2 * Real.pi, deriv (deriv (angularSupport K)) t * φ t) =
        ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * deriv (deriv φ) t := by
    simpa only [mul_comm] using hibp₁
  have hi₁ : IntervalIntegrable (fun t => angularSupport K t * φ t)
      volume 0 (2 * Real.pi) :=
    ((angularSupport_continuous K).intervalIntegrable 0 (2 * Real.pi)).mul_continuousOn
      hφ.continuousOn
  have hi₂ : IntervalIntegrable (fun t => deriv (deriv (angularSupport K)) t * φ t)
      volume 0 (2 * Real.pi) :=
    hdAC.intervalIntegrable_deriv.mul_continuousOn hφ.continuousOn
  calc
    (∫ t in (0 : ℝ)..2 * Real.pi, curvatureDensity K t * φ t) =
        ∫ t in (0 : ℝ)..2 * Real.pi,
          (angularSupport K t + deriv (deriv (angularSupport K)) t) * φ t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [curvatureDensity_eq_support_add_second_deriv_ae K hw] with t ht _
      rw [ht]
    _ = (∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * φ t) +
        ∫ t in (0 : ℝ)..2 * Real.pi, deriv (deriv (angularSupport K)) t * φ t := by
      simp_rw [add_mul]
      exact intervalIntegral.integral_add hi₁ hi₂
    _ = _ := by rw [hlink]

theorem integral_curvature_mul_eigenfunction (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (φ : ℝ → ℝ) (lam : ℝ)
    (hφ : AbsolutelyContinuousOnInterval φ 0 (2 * Real.pi))
    (hdφ : AbsolutelyContinuousOnInterval (deriv φ) 0 (2 * Real.pi))
    (hpφ : φ (2 * Real.pi) = φ 0)
    (hpdφ : deriv φ (2 * Real.pi) = deriv φ 0)
    (hode : ∀ t, deriv (deriv φ) t = lam * φ t) :
    (∫ t in (0 : ℝ)..2 * Real.pi, curvatureDensity K t * φ t) =
      (1 + lam) * ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * φ t := by
  rw [integral_curvature_mul_periodic_test K hw φ hφ hdφ hpφ hpdφ]
  simp_rw [hode]
  have he : (fun t : ℝ => angularSupport K t * (lam * φ t)) =
      fun t => lam * (angularSupport K t * φ t) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_const_mul]
  ring

namespace RealFourier

def cosWave (n : ℕ) (t : ℝ) : ℝ := Real.cos ((n : ℝ) * t)
def sinWave (n : ℕ) (t : ℝ) : ℝ := Real.sin ((n : ℝ) * t)

/-- The manuscript normalization, with the factor 1/pi. -/
def cosCoefficient (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * Real.pi, f t * cosWave n t) / Real.pi

def sinCoefficient (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * Real.pi, f t * sinWave n t) / Real.pi

theorem cosWave_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (cosWave n) (-(n : ℝ) * sinWave n t) t := by
  have h := ((hasDerivAt_id t).const_mul (n : ℝ)).cos
  convert h using 1
  · rfl
  · simp only [id_eq, sinWave, mul_one]
    ring

theorem sinWave_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (sinWave n) ((n : ℝ) * cosWave n t) t := by
  have h := ((hasDerivAt_id t).const_mul (n : ℝ)).sin
  convert h using 1
  · rfl
  · simp only [id_eq, cosWave, mul_one]
    ring

theorem cosWave_deriv (n : ℕ) :
    deriv (cosWave n) = fun t => -(n : ℝ) * sinWave n t :=
  funext fun t => (cosWave_hasDerivAt n t).deriv

theorem sinWave_deriv (n : ℕ) :
    deriv (sinWave n) = fun t => (n : ℝ) * cosWave n t :=
  funext fun t => (sinWave_hasDerivAt n t).deriv

theorem cosWave_second_deriv (n : ℕ) (t : ℝ) :
    deriv (deriv (cosWave n)) t = -(n : ℝ) ^ 2 * cosWave n t := by
  rw [cosWave_deriv, ((sinWave_hasDerivAt n t).const_mul (-(n : ℝ))).deriv]
  ring

theorem sinWave_second_deriv (n : ℕ) (t : ℝ) :
    deriv (deriv (sinWave n)) t = -(n : ℝ) ^ 2 * sinWave n t := by
  rw [sinWave_deriv, ((cosWave_hasDerivAt n t).const_mul (n : ℝ)).deriv]
  ring

theorem cosWave_contDiff (n : ℕ) : ContDiff ℝ 1 (cosWave n) := by
  unfold cosWave
  fun_prop

theorem sinWave_contDiff (n : ℕ) : ContDiff ℝ 1 (sinWave n) := by
  unfold sinWave
  fun_prop

theorem cosWave_deriv_contDiff (n : ℕ) : ContDiff ℝ 1 (deriv (cosWave n)) := by
  rw [cosWave_deriv]
  change ContDiff ℝ 1 (fun t => (-(n : ℝ)) * sinWave n t)
  unfold sinWave
  fun_prop

theorem sinWave_deriv_contDiff (n : ℕ) : ContDiff ℝ 1 (deriv (sinWave n)) := by
  rw [sinWave_deriv]
  change ContDiff ℝ 1 (fun t => (n : ℝ) * cosWave n t)
  unfold cosWave
  fun_prop

theorem cosWave_period_end (n : ℕ) : cosWave n (2 * Real.pi) = 1 :=
  Real.cos_nat_mul_two_pi n

theorem sinWave_period_end (n : ℕ) : sinWave n (2 * Real.pi) = 0 := by
  simpa only [sinWave, sub_zero, Real.sin_zero, neg_zero] using
    Real.sin_nat_mul_two_pi_sub (0 : ℝ) n

/-- This coefficient identity holds for the support and curvature of every
actual constant-width body, at every natural frequency. -/
theorem curvature_cosCoefficient (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (n : ℕ) :
    cosCoefficient (curvatureDensity K) n =
      (1 - (n : ℝ) ^ 2) * cosCoefficient (angularSupport K) n := by
  have hi := integral_curvature_mul_eigenfunction K hw (cosWave n) (-(n : ℝ) ^ 2)
    (cosWave_contDiff n).contDiffOn.absolutelyContinuousOnInterval
    (cosWave_deriv_contDiff n).contDiffOn.absolutelyContinuousOnInterval
    (by simp [cosWave_period_end, cosWave])
    (by simp only [cosWave_deriv, sinWave_period_end]; simp [sinWave])
    (cosWave_second_deriv n)
  unfold cosCoefficient
  rw [hi]
  ring

theorem curvature_sinCoefficient (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) (n : ℕ) :
    sinCoefficient (curvatureDensity K) n =
      (1 - (n : ℝ) ^ 2) * sinCoefficient (angularSupport K) n := by
  have hi := integral_curvature_mul_eigenfunction K hw (sinWave n) (-(n : ℝ) ^ 2)
    (sinWave_contDiff n).contDiffOn.absolutelyContinuousOnInterval
    (sinWave_deriv_contDiff n).contDiffOn.absolutelyContinuousOnInterval
    (by rw [sinWave_period_end]; simp [sinWave])
    (by simp [sinWave_deriv, cosWave_period_end, cosWave])
    (sinWave_second_deriv n)
  unfold sinCoefficient
  rw [hi]
  ring

theorem curvature_first_coefficients (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    cosCoefficient (curvatureDensity K) 1 = 0 ∧
      sinCoefficient (curvatureDensity K) 1 = 0 := by
  constructor
  · rw [curvature_cosCoefficient K hw]
    norm_num
  · rw [curvature_sinCoefficient K hw]
    norm_num

end RealFourier

/-- Integration by parts for the true support and curvature. This is an
analytic identity only; identifying its half with planar Lebesgue area is
the remaining geometric area theorem. -/
theorem support_curvature_integral_energy (K : ConvexBody) {w : ℝ}
    (hw : HasConstantWidth K.carrier w) :
    (∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * curvatureDensity K t) =
      (∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t ^ 2) -
        ∫ t in (0 : ℝ)..2 * Real.pi, deriv (angularSupport K) t ^ 2 := by
  have hAC := angularSupport_absolutelyContinuous K hw 0 (2 * Real.pi)
  have hdAC := angularSupport_deriv_absolutelyContinuous K hw 0 (2 * Real.pi)
  have hp : angularSupport K (2 * Real.pi) = angularSupport K 0 := by
    simpa only [zero_add] using angularSupport_periodic K 0
  have hdp : deriv (angularSupport K) (2 * Real.pi) =
      deriv (angularSupport K) 0 := by
    simpa only [zero_add] using angularSupport_deriv_periodic K hw 0
  have hibp := hAC.integral_mul_deriv_eq_deriv_mul hdAC
  rw [hp, hdp] at hibp
  simp only [sub_self, zero_sub, ← pow_two] at hibp
  have hi₁ : IntervalIntegrable (fun t => angularSupport K t ^ 2)
      volume 0 (2 * Real.pi) :=
    ((angularSupport_continuous K).pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hi₂ : IntervalIntegrable
      (fun t => angularSupport K t * deriv (deriv (angularSupport K)) t)
      volume 0 (2 * Real.pi) :=
    hdAC.intervalIntegrable_deriv.continuousOn_mul (angularSupport_continuous K).continuousOn
  calc
    (∫ t in (0 : ℝ)..2 * Real.pi, angularSupport K t * curvatureDensity K t) =
        ∫ t in (0 : ℝ)..2 * Real.pi,
          angularSupport K t ^ 2 +
            angularSupport K t * deriv (deriv (angularSupport K)) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [curvatureDensity_eq_support_add_second_deriv_ae K hw] with t ht _
      rw [ht]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hi₁ hi₂, hibp]
      ring

end Linderholm
