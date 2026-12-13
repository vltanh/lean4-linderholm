/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CurvaturePerturbationEnergy
public import Linderholm.SwitchPrimitive
public import Linderholm.ActualActiveAverage

/-!
# Folding the actual area variation into the calibrated sector

The linear term in the exact area expansion is identified with the true
dihedral curvature average. No symmetry of the perturbed body is assumed.
Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators

namespace Linderholm.CurvaturePerturbationEnergy

open RealFourier
open SevenPointConvolution (sampleShift)

def linearDensity (K : ConvexBody) (t : ℝ) : ℝ :=
  centeredSupport heptagonBody 1 t * ActualRecovery.deviation K t

theorem deviation_periodic (K : ConvexBody) :
    Function.Periodic (ActualRecovery.deviation K) (2 * Real.pi) := by
  intro t
  simp only [ActualRecovery.deviation, centeredCurvature_periodic K 1 t,
    ActualRecovery.referenceStep_full_periodic t]

theorem deviation_intervalIntegrable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (a b : ℝ) : IntervalIntegrable (ActualRecovery.deviation K) volume a b :=
  bounded_intervalIntegrable (ActualRecovery.deviation_measurable K)
    (ActualRecovery.deviation_abs_le K hw) a b

theorem deviation_integral_zero (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    (∫ t in (0 : ℝ)..2 * Real.pi, ActualRecovery.deviation K t) = 0 :=
  integral_zero_of_ae_antipodal (deviation_intervalIntegrable K hw _ _)
    (deviation_intervalIntegrable K hw _ _) (SwitchPrimitive.deviation_antipodal K hw)

theorem linearDensity_periodic (K : ConvexBody) :
    Function.Periodic (linearDensity K) (2 * Real.pi) := by
  intro t
  simp only [linearDensity, centeredSupport_periodic heptagonBody 1 t, deviation_periodic K t]

theorem linearDensity_antipodal (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    ∀ᵐ t : ℝ, linearDensity K (t + Real.pi) = linearDensity K t := by
  filter_upwards [SwitchPrimitive.deviation_antipodal K hw] with t ht
  simp only [linearDensity, centeredSupport_antipodal heptagonBody reuleauxHeptagon_constantWidth,
    ht, neg_mul_neg]

theorem linearDensity_intervalIntegrable (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (a b : ℝ) : IntervalIntegrable (linearDensity K) volume a b :=
  (deviation_intervalIntegrable K hw a b).continuousOn_mul
    (centeredSupport_continuous heptagonBody 1).continuousOn

theorem heptagon_centered_sector {u : ℝ} (hu : u ∈ Icc (-heptagonL) heptagonL) (j : Fin 7) :
    centeredSupport heptagonBody 1 (u + sampleShift j) = HeptagonCalibration.reference u := by
  have ha : sampleShift j = HeptagonSupport.angle (j.val : ℤ) := by
    unfold sampleShift HeptagonSupport.angle heptagonP
    push_cast
    ring
  have h := HeptagonSupport.support_vertex_cell (j.val : ℤ) hu.1 hu.2
  change angularSupport heptagonBody (HeptagonSupport.angle (j.val : ℤ) + u) = _ at h
  unfold centeredSupport HeptagonCalibration.reference
  rw [ha, add_comm u, h]
  norm_num

theorem deviation_sector (K : ConvexBody) {u : ℝ} (hu : u ∈ Icc 0 heptagonL) (j : Fin 7) :
    ActualRecovery.deviation K (u + sampleShift j) = curvatureDensity K (u + sampleShift j) ∧
    ActualRecovery.deviation K (-u + sampleShift j) = curvatureDensity K (-u + sampleShift j) := by
  have hc := DihedralAverage.cosine_seven_nonneg hu
  constructor
  · simp only [ActualRecovery.deviation, ActualRecovery.referenceStep,
      DihedralAverage.cosine_seven_shift, if_pos hc, centeredCurvature]
    ring
  · simp only [ActualRecovery.deviation, ActualRecovery.referenceStep,
      DihedralAverage.cosine_seven_reflected_shift, if_pos hc, centeredCurvature]
    ring

theorem averaged_linearDensity (K : ConvexBody) {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    DihedralAverage.even (linearDensity K) u =
      HeptagonCalibration.reference u * DihedralAverage.density K u := by
  have hp (j : Fin 7) : linearDensity K (u + sampleShift j) =
      HeptagonCalibration.reference u * curvatureDensity K (u + sampleShift j) := by
    rw [linearDensity, heptagon_centered_sector ⟨by linarith [heptagonL_pos], hu.2⟩,
      (deviation_sector K hu j).1]
  have hm (j : Fin 7) : linearDensity K (-u + sampleShift j) =
      HeptagonCalibration.reference u * curvatureDensity K (-u + sampleShift j) := by
    rw [linearDensity, heptagon_centered_sector ⟨by linarith [hu.2], by linarith [hu.1, heptagonL_pos]⟩,
      (deviation_sector K hu j).2]
    simp only [HeptagonCalibration.reference, Real.cos_neg]
  simp only [DihedralAverage.even, DihedralAverage.orbit, DihedralAverage.density,
    hp, hm, ← Finset.mul_sum]
  ring

theorem linearVariation_eq_linearDensity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    linearVariation K = ∫ t in (0 : ℝ)..2 * Real.pi, linearDensity K t := by
  have he : linearVariation K =
      ∫ t in (0 : ℝ)..2 * Real.pi, angularSupport heptagonBody t * ActualRecovery.deviation K t := by
    unfold linearVariation
    apply intervalIntegral.integral_congr_ae
    filter_upwards [deviation_eq_difference_ae K] with t ht _
    rw [ht]
  have hf : (fun t => angularSupport heptagonBody t * ActualRecovery.deviation K t) =
      fun t => linearDensity K t + (1 / 2 : ℝ) * ActualRecovery.deviation K t := by
    funext t
    unfold linearDensity centeredSupport
    ring
  rw [he, hf, intervalIntegral.integral_add (linearDensity_intervalIntegrable K hw _ _)
    ((deviation_intervalIntegrable K hw _ _).const_mul _),
    intervalIntegral.integral_const_mul, deviation_integral_zero K hw, mul_zero, add_zero]

/-- The exact linear term used in both actual-body calibrations. -/
theorem linearVariation_folded (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    linearVariation K = 28 * ∫ u in (0 : ℝ)..heptagonL,
      HeptagonCalibration.reference u * DihedralAverage.density K u := by
  rw [linearVariation_eq_linearDensity K hw,
    DihedralAverage.folded_even_integral (linearDensity_periodic K)
      (linearDensity_antipodal K hw) (linearDensity_intervalIntegrable K hw)]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le heptagonL_pos.le] at hu
  exact averaged_linearDensity K hu

theorem area_expansion_folded (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    K.area = heptagonArea +
      28 * (∫ u in (0 : ℝ)..heptagonL,
        HeptagonCalibration.reference u * DihedralAverage.density K u) - actualEnergy K := by
  rw [area_expansion K hw, linearVariation_folded K hw]

end Linderholm.CurvaturePerturbationEnergy
