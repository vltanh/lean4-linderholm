/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.DihedralDefect
public import Linderholm.MiddleConstants

/-!
# The exact mean of the fourteen actual right-triangle samples

The reflected sample family is reduced by finite orbit periodicity. Its
mean is a three-point functional of the true dihedral support average.
The actual mixed Green formula then identifies its deficit with the proved
kernel calibration and gives the global spread bound.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Linderholm.DihedralAverage

open SevenPointConvolution (sampleShift)
open ResidualRecovery (sampleMean)

def centered (K : ConvexBody) (t : ℝ) : ℝ := support K t - 1 / 2
def negativeTriangle (f : ℝ → ℝ) (t a : ℝ) : ℝ :=
  -f (t + a) + Real.cos a * f t + Real.sin a * f (t + Real.pi / 2)

def activeMean (K : ConvexBody) (z : ℝ) : ℝ :=
  (sampleMean (ActualRecovery.plusSamples K z) + sampleMean (ActualRecovery.minusSamples K z)) / 2

theorem even_centeredSupport (K : ConvexBody) : even (centeredSupport K 1) = centered K := by
  funext t
  change even (fun u => angularSupport K u - (1 : ℝ) / 2) t = centered K t
  rw [even_sub, even_const]
  rfl

theorem centered_even (K : ConvexBody) (t : ℝ) : centered K (-t) = centered K t := by
  rw [centered, support_even]
  rfl

theorem centered_periodic (K : ConvexBody) : Function.Periodic (centered K) (2 * heptagonP) := by
  intro t
  simp only [centered, support_periodic K t]

theorem centered_half_period (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    centered K (t + heptagonP) = -centered K t := by
  rw [centered, support_half_period K hw]
  unfold centered
  ring

theorem centered_eq_reference_add (K : ConvexBody) (t : ℝ) :
    centered K t = HeptagonCalibration.reference t + perturbation K t := by
  unfold centered HeptagonCalibration.reference perturbation
  ring

theorem sampleMean_negativeTriangle (f : ℝ → ℝ) (t a : ℝ) :
    sampleMean (fun j : Fin 7 => negativeTriangle f (t + sampleShift j) a) =
      negativeTriangle (orbit f) t a := by
  have h₁ (j : Fin 7) : t + sampleShift j + a = (t + a) + sampleShift j := by ring
  have h₂ (j : Fin 7) : t + sampleShift j + Real.pi / 2 =
      (t + Real.pi / 2) + sampleShift j := by ring
  simp only [sampleMean, negativeTriangle, h₁, h₂, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, orbit]
  ring

theorem reflected_negativeTriangle {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi)) (t a : ℝ) :
    negativeTriangle (orbit f) (heptagonL - t) (Real.pi / 2 - a) =
      -orbit f (-t - a) + Real.sin a * orbit f (-t - Real.pi / 2) + Real.cos a * orbit f (-t) := by
  have h₁ := (orbit_periodic hp).nat_mul 2 (-t - a)
  have h₂ := (orbit_periodic hp).nat_mul 2 (-t - Real.pi / 2)
  have h₃ := (orbit_periodic hp).nat_mul 2 (-t)
  have he₁ : -t - a + (2 : ℝ) * (2 * heptagonP) = heptagonL - t + (Real.pi / 2 - a) := by
    unfold heptagonL heptagonP
    ring
  have he₂ : -t - Real.pi / 2 + (2 : ℝ) * (2 * heptagonP) = heptagonL - t := by
    unfold heptagonL heptagonP
    ring
  have he₃ : -t + (2 : ℝ) * (2 * heptagonP) = heptagonL - t + Real.pi / 2 := by
    unfold heptagonL heptagonP
    ring
  rw [Nat.cast_ofNat, he₁] at h₁
  rw [Nat.cast_ofNat, he₂] at h₂
  rw [Nat.cast_ofNat, he₃] at h₃
  rw [negativeTriangle, h₁, h₂, h₃, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

theorem reflected_pair_average {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi)) (t a : ℝ) :
    (negativeTriangle (orbit f) t a +
      negativeTriangle (orbit f) (heptagonL - t) (Real.pi / 2 - a)) / 2 =
        negativeTriangle (even f) t a := by
  rw [reflected_negativeTriangle hp]
  unfold negativeTriangle even
  rw [show -(t + a) = -t - a by ring,
    show -(t + Real.pi / 2) = -t - Real.pi / 2 by ring]
  ring

theorem negativeTriangle_eq (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t a : ℝ) :
    negativeTriangle (centeredSupport K 1) t a =
      -SupportModel.numeratorOscillation (angularSupport K) t a := by
  rw [← SevenPointConvolution.triangleOscillation_eq K hw a t]
  unfold negativeTriangle SevenPointConvolution.triangleOscillation
  ring

theorem activeMean_eq_triangle (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (z : ℝ) :
    activeMean K z = negativeTriangle (centered K) (HeptagonRight.orientation z) (heptagonAlpha z) := by
  have hp : ActualRecovery.plusSamples K z = fun j : Fin 7 =>
      negativeTriangle (centeredSupport K 1) (HeptagonRight.orientation z + sampleShift j)
        (heptagonAlpha z) := by
    funext j
    exact (negativeTriangle_eq K hw _ _).symm
  have hm : ActualRecovery.minusSamples K z = fun j : Fin 7 =>
      negativeTriangle (centeredSupport K 1) ((heptagonL - HeptagonRight.orientation z) + sampleShift j)
        (Real.pi / 2 - heptagonAlpha z) := by
    funext j
    exact (negativeTriangle_eq K hw _ _).symm
  rw [activeMean, hp, hm, sampleMean_negativeTriangle, sampleMean_negativeTriangle,
    reflected_pair_average (centeredSupport_periodic K 1), even_centeredSupport]

theorem folded_triangle {f : ℝ → ℝ}
    (he : ∀ t, f (-t) = f t) (hp : Function.Periodic f (2 * heptagonP))
    (ha : ∀ t, f (t + heptagonP) = -f t) (z : ℝ) :
    negativeTriangle f (HeptagonRight.orientation z) (heptagonAlpha z) =
      -Real.cos (heptagonAlpha z) * f (HeptagonCalibration.knot z 0) +
        Real.sin (heptagonAlpha z) * f (HeptagonCalibration.knot z 1) +
          f (HeptagonCalibration.knot z 2) := by
  have h₁ := ha (-HeptagonCalibration.knot z 0)
  rw [he] at h₁
  have e₁ : -HeptagonCalibration.knot z 0 + heptagonP = HeptagonRight.orientation z := by
    simp only [HeptagonCalibration.knot, Matrix.cons_val_zero]
    ring
  rw [e₁] at h₁
  have h₂ := hp.nat_mul 2 (HeptagonCalibration.knot z 1)
  have e₂ : HeptagonCalibration.knot z 1 + (2 : ℝ) * (2 * heptagonP) =
      HeptagonRight.orientation z + Real.pi / 2 := by
    simp [HeptagonCalibration.knot, heptagonL, heptagonP]
    ring
  rw [Nat.cast_ofNat, e₂] at h₂
  have h₃ := hp (-HeptagonCalibration.knot z 2 + heptagonP)
  have e₃ : (-HeptagonCalibration.knot z 2 + heptagonP) + 2 * heptagonP =
      HeptagonRight.orientation z + heptagonAlpha z := by
    simp [HeptagonCalibration.knot]
    ring
  rw [e₃, ha, he] at h₃
  rw [negativeTriangle, h₁, h₂, h₃]
  ring

theorem activeMean_folded (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (z : ℝ) :
    activeMean K z =
      -Real.cos (heptagonAlpha z) * centered K (HeptagonCalibration.knot z 0) +
        Real.sin (heptagonAlpha z) * centered K (HeptagonCalibration.knot z 1) +
          centered K (HeptagonCalibration.knot z 2) := by
  rw [activeMean_eq_triangle K hw]
  exact folded_triangle (centered_even K) (centered_periodic K) (centered_half_period K hw) z

theorem reference_mean (z : ℝ) :
    SupportModel.numeratorMean (heptagonAlpha z) = MiddleConstants.referenceMean z := by
  unfold SupportModel.numeratorMean MiddleConstants.referenceMean heptagonAlpha HeptagonRoot.U
  rw [Real.cos_arctan, Real.sin_arctan]
  ring

theorem reference_centered_on_sector {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    HeptagonIsosceles.f u = HeptagonCalibration.reference u := by
  have h := HeptagonSupport.support_vertex_cell 0 (t := u)
    (by linarith [hu.1, heptagonL_pos]) hu.2
  simp only [HeptagonSupport.angle, Int.cast_zero, mul_zero, zero_add] at h
  change Linderholm.support reuleauxHeptagon (normal u) - 1 / 2 =
    heptagonCircumradius * Real.cos u - 1 / 2
  exact congrArg (fun y : ℝ => y - 1 / 2) h

theorem reference_folded {z : ℝ} (hz : RootSpecification z) :
    -Real.cos (heptagonAlpha z) * HeptagonCalibration.reference (HeptagonCalibration.knot z 0) +
      Real.sin (heptagonAlpha z) * HeptagonCalibration.reference (HeptagonCalibration.knot z 1) +
        HeptagonCalibration.reference (HeptagonCalibration.knot z 2) =
          MiddleConstants.referenceAmplitude z := by
  have hfold := folded_triangle HeptagonIsosceles.f_even HeptagonIsosceles.f_periodic
    HeptagonIsosceles.f_half_period z
  have href (j : Fin 3) := reference_centered_on_sector
    (Ioo_subset_Icc_self (HeptagonCalibration.knot_mem_half_cell hz j))
  simp_rw [href] at hfold
  rw [← hfold]
  change negativeTriangle (centeredSupport heptagonBody 1) _ _ = _
  rw [negativeTriangle_eq heptagonBody reuleauxHeptagon_constantWidth]
  unfold SupportModel.numeratorOscillation MiddleConstants.referenceAmplitude angularSupport
  rw [← SupportTriangles.numerator_eq_supportModel,
    show SupportTriangles.numerator heptagonBody (HeptagonRight.orientation z) (heptagonAlpha z) =
      heptagonH z from HeptagonRight.numerator_at_orientation hz.1.le hz.2.1.le,
    reference_mean]
  ring

theorem activeMean_green (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) :
    activeMean K z = MiddleConstants.referenceAmplitude z -
      ∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.W z u * density K u := by
  have hg (j : Fin 3) := green_representation K hw
    (Ioo_subset_Icc_self (HeptagonCalibration.knot_mem_half_cell hz j))
  have hi (j : Fin 3) : IntervalIntegrable
      (fun u => HeptagonCalibration.green (HeptagonCalibration.knot z j) u * density K u)
        volume 0 heptagonL := (density_intervalIntegrable K hw _ _).continuousOn_mul
          (HeptagonCalibration.green_continuous _).continuousOn
  have hint : (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.W z u * density K u) =
      -Real.cos (heptagonAlpha z) *
        (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.green (HeptagonCalibration.knot z 0) u * density K u) +
      Real.sin (heptagonAlpha z) *
        (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.green (HeptagonCalibration.knot z 1) u * density K u) +
        ∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.green (HeptagonCalibration.knot z 2) u * density K u := by
    simp only [HeptagonCalibration.W, add_mul, mul_assoc]
    rw [intervalIntegral.integral_add ((hi 0).const_mul _ |>.add ((hi 1).const_mul _)) (hi 2),
      intervalIntegral.integral_add ((hi 0).const_mul _) ((hi 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [activeMean_folded K hw, centered_eq_reference_add, centered_eq_reference_add,
    centered_eq_reference_add, hg, hg, hg, hint, ← reference_folded hz]
  ring

/-- The actual fourteen-sample mean has the global calibrated lower bound.
No small-defect hypothesis is used. -/
theorem activeMean_lower (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) :
    MiddleConstants.referenceAmplitude z - (81 * Real.pi / 14000) * ActualRecovery.seventhDefect K ≤
      activeMean K z := by
  have h := HeptagonCalibration.weighted_slope hz (density K)
    (density_intervalIntegrable K hw 0 heptagonL) (fun u _ => (density_bounds K hw u).1)
  rw [← seventhDefect_eq_density K hw] at h
  rw [activeMean_green K hw hz]
  linarith

/-- This supplies the missing actual-body comparison used by the global
near- and middle-range certificates. -/
theorem spread_le_gamma (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) :
    ActualRecovery.spread K z ≤
      AspectComparison.reflectedAmplitude K (heptagonAlpha z) -
        MiddleConstants.referenceAmplitude z + (81 * Real.pi / 14000) * ActualRecovery.seventhDefect K := by
  have h := activeMean_lower K hw hz
  change ActualRecovery.globalMaximum K z - activeMean K z ≤ _
  unfold ActualRecovery.globalMaximum
  linarith

theorem calibration_identity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) :
    28 * (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.reference u * density K u) +
      (2 * heptagonArea / heptagonH z) *
        (ActualRecovery.globalMaximum K z - MiddleConstants.referenceAmplitude z) =
      28 * (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.calibration z u * density K u) +
        (2 * heptagonArea / heptagonH z) * ActualRecovery.spread K z := by
  have hiR := (density_intervalIntegrable K hw 0 heptagonL).continuousOn_mul
    (show Continuous HeptagonCalibration.reference by unfold HeptagonCalibration.reference; fun_prop).continuousOn
  have hiW := (density_intervalIntegrable K hw 0 heptagonL).continuousOn_mul
    (HeptagonCalibration.W_continuous z).continuousOn
  have hq : (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.calibration z u * density K u) =
      (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.reference u * density K u) -
        HeptagonCalibration.calibrationFactor z *
          ∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.W z u * density K u := by
    simp only [HeptagonCalibration.calibration, sub_mul, mul_assoc]
    rw [intervalIntegral.integral_sub hiR (hiW.const_mul _), intervalIntegral.integral_const_mul]
  have hspread : ActualRecovery.spread K z = ActualRecovery.globalMaximum K z - activeMean K z := rfl
  rw [hq, hspread, activeMean_green K hw hz]
  unfold HeptagonCalibration.calibrationFactor
  field_simp [ne_of_gt (heptagonH_pos hz.pos)]
  <;> ring

theorem weighted_local_calibration (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) :
    (154 / 125 : ℝ) * (∫ u in (0 : ℝ)..heptagonL, (heptagonL - u) * density K u) +
      (2 * heptagonArea / heptagonH z) * ActualRecovery.spread K z ≤
      28 * (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.reference u * density K u) +
        (2 * heptagonArea / heptagonH z) *
          (ActualRecovery.globalMaximum K z - MiddleConstants.referenceAmplitude z) := by
  have h := HeptagonCalibration.weighted_calibration hz (density K)
    (density_intervalIntegrable K hw 0 heptagonL) (fun u _ => (density_bounds K hw u).1)
  rw [calibration_identity K hw hz]
  linarith

end Linderholm.DihedralAverage
