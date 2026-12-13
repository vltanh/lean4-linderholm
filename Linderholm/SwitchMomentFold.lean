module

public import Linderholm.SwitchPrimitive

@[expose] public section

/-!
# Identification of the actual local moment with its dihedral sector average

The twenty-eight ramp moments fold into the nonnegative sector density used
by the geometric calibration.  The proof uses only the actual curvature
antipodality almost everywhere; no values at exceptional directions are
prescribed.
-/

noncomputable section

namespace Linderholm.SwitchPrimitive

open Set MeasureTheory
open scoped BigOperators
open PrimitiveRamp
open SevenPointConvolution (sampleShift)

theorem density_full_periodic (K : ConvexBody) :
    Function.Periodic (density K) (2 * Real.pi) := by
  intro t
  simp only [density, ActualRecovery.deviation, centeredCurvature_periodic K 1 t,
    ActualRecovery.referenceStep_full_periodic t]

theorem sum_fourteen_eq_twice_even (f : ℕ → ℝ)
    (hf : ∀ j < 7, f (j + 7) = f j) :
    (∑ j ∈ Finset.range 14, f j) = 2 * ∑ j ∈ Finset.range 7, f (2 * j) := by
  have h0 := hf 0 (by decide)
  have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide)
  have h4 := hf 4 (by decide)
  have h5 := hf 5 (by decide)
  have h6 := hf 6 (by decide)
  norm_num at h0 h1 h2 h3 h4 h5 h6
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6]
  <;> ring

theorem sum_fourteen_succ_eq_twice_even (f : ℕ → ℝ)
    (hf : ∀ j < 7, f (j + 7) = f j) (h14 : f 14 = f 0) :
    (∑ j ∈ Finset.range 14, f (j + 1)) = 2 * ∑ j ∈ Finset.range 7, f (2 * j) := by
  have h := sum_fourteen_eq_twice_even f hf
  have hs : (∑ j ∈ Finset.range 14, f (j + 1)) = ∑ j ∈ Finset.range 14, f j := by
    norm_num [Finset.sum_range_succ, h14]
    <;> ring
  exact hs.trans h

theorem density_sector (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {u : ℝ} (hu : u ∈ Icc 0 heptagonL) (j : Fin 7) :
    density K (u + sampleShift j) = curvatureDensity K (u + sampleShift j) ∧
    density K (-u + sampleShift j) = curvatureDensity K (-u + sampleShift j) := by
  have hc := DihedralAverage.cosine_seven_nonneg hu
  have hp : ActualRecovery.deviation K (u + sampleShift j) =
      curvatureDensity K (u + sampleShift j) := by
    simp only [ActualRecovery.deviation, ActualRecovery.referenceStep,
      DihedralAverage.cosine_seven_shift, if_pos hc, centeredCurvature]
    ring
  have hm : ActualRecovery.deviation K (-u + sampleShift j) =
      curvatureDensity K (-u + sampleShift j) := by
    simp only [ActualRecovery.deviation, ActualRecovery.referenceStep,
      DihedralAverage.cosine_seven_reflected_shift, if_pos hc, centeredCurvature]
    ring
  constructor
  · rw [density, hp, abs_of_nonneg (curvatureDensity_bounds K hw _).1]
  · rw [density, hm, abs_of_nonneg (curvatureDensity_bounds K hw _).1]

theorem sum_cell_densities (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ∀ᵐ u : ℝ, u ∈ Icc 0 heptagonL →
      (∑ j ∈ Finset.range 14, (leftDensity K j u + rightDensity K j u)) =
        28 * DihedralAverage.density K u := by
  have hplus : ∀ᵐ u : ℝ, ∀ j : ℕ,
      density K (((j + 7 : ℕ) : ℝ) * heptagonP + u) =
        density K ((j : ℝ) * heptagonP + u) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [DihedralAverage.ae_shift (density_antipodal K hw)
      ((j : ℝ) * heptagonP)] with u hu
    convert hu using 1 <;> congr 1 <;> push_cast <;> unfold heptagonP <;> ring
  have hminus : ∀ᵐ u : ℝ, ∀ j : ℕ,
      density K (((j + 7 : ℕ) : ℝ) * heptagonP - u) =
        density K ((j : ℝ) * heptagonP - u) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [DihedralAverage.ae_reflected_shift (density_antipodal K hw)
      ((j : ℝ) * heptagonP)] with u hu
    convert hu using 1 <;> congr 1 <;> push_cast <;> unfold heptagonP <;> ring
  filter_upwards [hplus, hminus] with u hp hm hu
  have h14 : density K ((14 : ℝ) * heptagonP - u) = density K (0 * heptagonP - u) := by
    convert density_full_periodic K (-u) using 1 <;> congr 1 <;> unfold heptagonP <;> ring
  have hsplus := sum_fourteen_eq_twice_even
    (fun j => density K ((j : ℝ) * heptagonP + u)) (fun j _ => hp j)
  have hsminus := sum_fourteen_succ_eq_twice_even
    (fun j => density K ((j : ℝ) * heptagonP - u)) (fun j _ => hm j)
    (by simpa only [Nat.cast_ofNat, Nat.cast_zero] using h14)
  simp_rw [leftDensity_value, rightDensity_value]
  rw [Finset.sum_add_distrib, hsplus, hsminus]
  have hP : (∑ j ∈ Finset.range 7, density K (((2 * j : ℕ) : ℝ) * heptagonP + u)) =
      ∑ j : Fin 7, curvatureDensity K (u + sampleShift j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have he : (((2 * j.val : ℕ) : ℝ) * heptagonP + u) = u + sampleShift j := by
      unfold sampleShift heptagonP
      push_cast
      ring
    rw [he, (density_sector K hw hu j).1]
  have hM : (∑ j ∈ Finset.range 7, density K (((2 * j : ℕ) : ℝ) * heptagonP - u)) =
      ∑ j : Fin 7, curvatureDensity K (-u + sampleShift j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have he : (((2 * j.val : ℕ) : ℝ) * heptagonP - u) = -u + sampleShift j := by
      unfold sampleShift heptagonP
      push_cast
      ring
    rw [he, (density_sector K hw hu j).2]
  rw [hP, hM]
  unfold DihedralAverage.density DihedralAverage.even DihedralAverage.orbit
  ring

theorem cellMoment_eq_distanceIntegral (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (j : ℕ) :
    cellMoment K j = ∫ u in (0 : ℝ)..heptagonL,
      (heptagonL - u) * (leftDensity K j u + rightDensity K j u) := by
  rw [cellMoment, tentMoment,
    firstMoment_eq_distanceMoment (leftDensity_isDensity K hw j),
    firstMoment_eq_distanceMoment (rightDensity_isDensity K hw j)]
  rw [← intervalIntegral.integral_add
    (((leftDensity_isDensity K hw j).intervalIntegrable _ _).continuousOn_mul (by fun_prop))
    (((rightDensity_isDensity K hw j).intervalIntegrable _ _).continuousOn_mul (by fun_prop))]
  apply intervalIntegral.integral_congr
  intro u _
  ring

/-- The actual full-circle ramp moment equals the exact moment appearing in
the dihedral calibration. -/
theorem localMoment_folded (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    localMoment K = 28 * ∫ u in (0 : ℝ)..heptagonL,
      (heptagonL - u) * DihedralAverage.density K u := by
  have hi (j : ℕ) : IntervalIntegrable
      (fun u => (heptagonL - u) * (leftDensity K j u + rightDensity K j u))
      volume 0 heptagonL :=
    (((leftDensity_isDensity K hw j).intervalIntegrable _ _).add
      ((rightDensity_isDensity K hw j).intervalIntegrable _ _)).continuousOn_mul (by fun_prop)
  unfold localMoment
  simp_rw [cellMoment_eq_distanceIntegral K hw]
  rw [← intervalIntegral.integral_finsetSum (fun j _ => hi j),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [sum_cell_densities K hw] with u hu hmem
  have hmem' : u ∈ Icc 0 heptagonL := by
    rw [uIoc_of_le heptagonL_pos.le] at hmem
    exact Ioc_subset_Icc_self hmem
  rw [← Finset.mul_sum, hu hmem']
  ring

end Linderholm.SwitchPrimitive
