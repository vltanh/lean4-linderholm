/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonGreen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The mixed-boundary Green formula without a smooth-curvature assumption

Two integrations by parts prove the Neumann--Dirichlet Green representation
for a function whose first derivative is absolutely continuous. The source
term is only required to agree almost everywhere with `g + g''`.

The specialization uses the kernel in `HeptagonGreen`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Linderholm.MixedGreen

def kernel (L x u : ℝ) : ℝ :=
  Real.cos (min x u) * Real.sin (L - max x u) / Real.cos L

theorem kernel_continuous (L x : ℝ) : Continuous (kernel L x) := by
  unfold kernel
  fun_prop

/-- The boundary concomitant of a harmonic test function and a weak solution
of the support equation. Absolute continuity is sufficient for both uses of
integration by parts. -/
theorem harmonic_test {g v φ : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hdg : AbsolutelyContinuousOnInterval (deriv g) a b)
    (hφ : AbsolutelyContinuousOnInterval φ a b)
    (hdφ : AbsolutelyContinuousOnInterval (deriv φ) a b)
    (hφode : ∀ u, deriv (deriv φ) u = -φ u)
    (hode : ∀ᵐ u, v u = g u + deriv (deriv g) u) :
    (∫ u in a..b, φ u * v u) =
      φ b * deriv g b - φ a * deriv g a - deriv φ b * g b + deriv φ a * g a := by
  have hibp₁ := hφ.integral_mul_deriv_eq_deriv_mul hdg
  have hibp₂ := hdφ.integral_mul_deriv_eq_deriv_mul hg
  simp_rw [hφode, neg_mul] at hibp₂
  rw [intervalIntegral.integral_neg] at hibp₂
  have hi₀ : IntervalIntegrable (fun u => φ u * g u) volume a b :=
    (hφ.continuousOn.mul hg.continuousOn).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun u => φ u * deriv (deriv g) u) volume a b :=
    hdg.intervalIntegrable_deriv.continuousOn_mul hφ.continuousOn
  calc
    (∫ u in a..b, φ u * v u) =
        ∫ u in a..b, φ u * (g u + deriv (deriv g) u) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hode] with u hu _
      rw [hu]
    _ = (∫ u in a..b, φ u * g u) +
        ∫ u in a..b, φ u * deriv (deriv g) u := by
      simp_rw [mul_add]
      exact intervalIntegral.integral_add hi₀ hi₂
    _ = _ := by linarith

theorem cos_deriv : deriv Real.cos = fun u => -Real.sin u :=
  funext fun u => (Real.hasDerivAt_cos u).deriv

theorem cos_second_deriv (u : ℝ) : deriv (deriv Real.cos) u = -Real.cos u := by
  rw [cos_deriv]
  exact ((Real.hasDerivAt_sin u).neg).deriv

theorem reflected_sin_deriv (L : ℝ) :
    deriv (fun u => Real.sin (L - u)) = fun u => -Real.cos (L - u) := by
  funext u
  convert (((hasDerivAt_id u).const_sub L).sin).deriv using 1 <;> simp only [id] <;> ring

theorem reflected_sin_second_deriv (L u : ℝ) :
    deriv (deriv (fun t => Real.sin (L - t))) u = -Real.sin (L - u) := by
  rw [reflected_sin_deriv]
  convert ((((hasDerivAt_id u).const_sub L).cos).neg).deriv using 1
  · rfl
  · simp only [id] <;> ring

theorem left_integral {g v : ℝ → ℝ} {x : ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 x)
    (hdg : AbsolutelyContinuousOnInterval (deriv g) 0 x)
    (hode : ∀ᵐ u, v u = g u + deriv (deriv g) u)
    (hzero : deriv g 0 = 0) :
    (∫ u in (0 : ℝ)..x, Real.cos u * v u) =
      Real.cos x * deriv g x + Real.sin x * g x := by
  have hcos : ContDiff ℝ 1 Real.cos := by fun_prop
  have hdcos : ContDiff ℝ 1 (deriv Real.cos) := by
    rw [cos_deriv]
    fun_prop
  have h := harmonic_test hg hdg hcos.contDiffOn.absolutelyContinuousOnInterval
    hdcos.contDiffOn.absolutelyContinuousOnInterval cos_second_deriv hode
  simpa only [cos_deriv, hzero, Real.cos_zero, Real.sin_zero,
    mul_zero, zero_mul, sub_zero, neg_mul, sub_neg_eq_add, neg_zero, add_zero] using h

theorem right_integral {g v : ℝ → ℝ} {L x : ℝ}
    (hg : AbsolutelyContinuousOnInterval g x L)
    (hdg : AbsolutelyContinuousOnInterval (deriv g) x L)
    (hode : ∀ᵐ u, v u = g u + deriv (deriv g) u)
    (hend : g L = 0) :
    (∫ u in x..L, Real.sin (L - u) * v u) =
      -Real.sin (L - x) * deriv g x - Real.cos (L - x) * g x := by
  have hsin : ContDiff ℝ 1 (fun u => Real.sin (L - u)) := by fun_prop
  have hdsin : ContDiff ℝ 1 (deriv (fun u => Real.sin (L - u))) := by
    rw [reflected_sin_deriv]
    fun_prop
  have h := harmonic_test hg hdg hsin.contDiffOn.absolutelyContinuousOnInterval
    hdsin.contDiffOn.absolutelyContinuousOnInterval (reflected_sin_second_deriv L) hode
  simp only [reflected_sin_deriv, sub_self, Real.sin_zero, Real.cos_zero,
    hend, zero_mul, mul_zero] at h
  linarith

theorem source_intervalIntegrable {g v : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hdg : AbsolutelyContinuousOnInterval (deriv g) a b)
    (hode : ∀ᵐ u, v u = g u + deriv (deriv g) u) :
    IntervalIntegrable v volume a b := by
  exact (hg.continuousOn.intervalIntegrable.add hdg.intervalIntegrable_deriv).congr_ae
    (ae_restrict_of_ae (hode.mono fun _ h => h.symm))

/-- The exact integral split at the pole of the Green kernel. -/
theorem split_integral {v : ℝ → ℝ} {L x : ℝ}
    (hx : x ∈ Icc 0 L) (hi : IntervalIntegrable v volume 0 L) :
    (∫ u in (0 : ℝ)..L, kernel L x u * v u) =
      Real.sin (L - x) / Real.cos L * (∫ u in (0 : ℝ)..x, Real.cos u * v u) +
      Real.cos x / Real.cos L * (∫ u in x..L, Real.sin (L - u) * v u) := by
  have hik := hi.continuousOn_mul (kernel_continuous L x).continuousOn
  have hi₀ := hik.mono_set (by
    rw [uIcc_of_le hx.1, uIcc_of_le (hx.1.trans hx.2)]
    exact Icc_subset_Icc le_rfl hx.2)
  have hi₁ := hik.mono_set (by
    rw [uIcc_of_le hx.2, uIcc_of_le (hx.1.trans hx.2)]
    exact Icc_subset_Icc hx.1 le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
  congr 1
  · calc
      (∫ u in (0 : ℝ)..x, kernel L x u * v u) =
          ∫ u in (0 : ℝ)..x, Real.sin (L - x) / Real.cos L * (Real.cos u * v u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hx.1] at hu
        change kernel L x u * v u = _
        rw [kernel, min_eq_right hu.2, max_eq_left hu.2]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  · calc
      (∫ u in x..L, kernel L x u * v u) =
          ∫ u in x..L, Real.cos x / Real.cos L * (Real.sin (L - u) * v u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hx.2] at hu
        change kernel L x u * v u = _
        rw [kernel, min_eq_left hu.1, max_eq_right hu.1]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _

/-- Green representation for the mixed boundary conditions, including both
endpoints. No twice-continuous differentiability is required. -/
theorem representation {g v : ℝ → ℝ} {L x : ℝ}
    (hcos : Real.cos L ≠ 0) (hx : x ∈ Icc 0 L)
    (hg : ∀ a b, AbsolutelyContinuousOnInterval g a b)
    (hdg : ∀ a b, AbsolutelyContinuousOnInterval (deriv g) a b)
    (hode : ∀ᵐ u, v u = g u + deriv (deriv g) u)
    (hzero : deriv g 0 = 0) (hend : g L = 0) :
    g x = -(∫ u in (0 : ℝ)..L, kernel L x u * v u) := by
  rw [split_integral hx (source_intervalIntegrable (hg 0 L) (hdg 0 L) hode),
    left_integral (hg 0 x) (hdg 0 x) hode hzero,
    right_integral (hg x L) (hdg x L) hode hend]
  have htrig : Real.sin (L - x) * Real.sin x - Real.cos x * Real.cos (L - x) =
      -Real.cos L := by
    have h := Real.cos_add (L - x) x
    rw [sub_add_cancel] at h
    nlinarith
  field_simp [hcos]
  have hm := congrArg (fun y : ℝ => g x * y) htrig
  nlinarith only [hm]

/-- The kernel used in the right and isosceles calibrations is this exact
weak-solution Green kernel. -/
theorem heptagon_representation {g v : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Icc 0 heptagonL)
    (hg : ∀ a b, AbsolutelyContinuousOnInterval g a b)
    (hdg : ∀ a b, AbsolutelyContinuousOnInterval (deriv g) a b)
    (hode : ∀ᵐ u, v u = g u + deriv (deriv g) u)
    (hzero : deriv g 0 = 0) (hend : g heptagonL = 0) :
    g x = -(∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.green x u * v u) := by
  exact representation (ne_of_gt heptagon_cos_pos) hx hg hdg hode hzero hend

end Linderholm.MixedGreen
