/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.ActualActiveAverage

/-!
# The fourteen actual isosceles active samples

The signed isosceles calibration is applied to the actual dihedral density.
This proves both its global seventh-defect slope and its local weighted
calibration for arbitrary width-one convex bodies.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Linderholm.DihedralAverage

open SevenPointConvolution (sampleShift)
open ResidualRecovery (sampleMean)

def shiftedLeg (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * f t - f (t - Real.pi / 4) - f (t + Real.pi / 4)

def isoPlusSamples (K : ConvexBody) (j : Fin 7) : ℝ :=
  shiftedLeg (centeredSupport K 1) (HeptagonIsoCalibration.active + sampleShift j)
def isoMinusSamples (K : ConvexBody) (j : Fin 7) : ℝ :=
  shiftedLeg (centeredSupport K 1) (-HeptagonIsoCalibration.active + sampleShift j)
def isoActiveMean (K : ConvexBody) : ℝ :=
  (sampleMean (isoPlusSamples K) + sampleMean (isoMinusSamples K)) / 2
def isoSpread (K : ConvexBody) : ℝ := isoscelesAmplitude K - isoActiveMean K

theorem shiftedLeg_eq (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    shiftedLeg (centeredSupport K 1) t = isoscelesOscillation K (t - Real.pi / 4) := by
  have hp : angularSupport K ((t - Real.pi / 4) + Real.pi) =
      1 - angularSupport K (t - Real.pi / 4) := by
    linarith [angularSupport_antipodal K hw (t - Real.pi / 4)]
  have hm : angularSupport K ((t - Real.pi / 4) + 3 * Real.pi / 2) =
      1 - angularSupport K (t + Real.pi / 4) := by
    have h := angularSupport_antipodal K hw (t + Real.pi / 4)
    rw [show (t + Real.pi / 4) + Real.pi = (t - Real.pi / 4) + 3 * Real.pi / 2 by ring] at h
    linarith
  unfold shiftedLeg centeredSupport isoscelesOscillation isoscelesLeg SupportModel.leg SupportModel.legMean
  rw [sub_add_cancel, hp, hm]
  ring

theorem shiftedLeg_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) (t : ℝ) :
    shiftedLeg (centeredSupport K 1) t ≤ isoscelesAmplitude K := by
  rw [shiftedLeg_eq K hw]
  exact (le_abs_self _).trans ((isoscelesAmplitude_spec K hw).1 _)

theorem isoSpread_nonneg (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    0 ≤ isoSpread K := by
  have hp := ResidualRecovery.sampleMean_le (fun j : Fin 7 => shiftedLeg_le K hw
    (HeptagonIsoCalibration.active + sampleShift j))
  have hm := ResidualRecovery.sampleMean_le (fun j : Fin 7 => shiftedLeg_le K hw
    (-HeptagonIsoCalibration.active + sampleShift j))
  unfold isoSpread isoActiveMean isoPlusSamples isoMinusSamples
  linarith

theorem sampleMean_shiftedLeg (f : ℝ → ℝ) (t : ℝ) :
    sampleMean (fun j : Fin 7 => shiftedLeg f (t + sampleShift j)) = shiftedLeg (orbit f) t := by
  have hm (j : Fin 7) : t + sampleShift j - Real.pi / 4 =
      (t - Real.pi / 4) + sampleShift j := by ring
  have hp (j : Fin 7) : t + sampleShift j + Real.pi / 4 =
      (t + Real.pi / 4) + sampleShift j := by ring
  simp only [sampleMean, shiftedLeg, hm, hp, Finset.sum_sub_distrib, ← Finset.mul_sum, orbit]
  ring

theorem shiftedLeg_even_pair (f : ℝ → ℝ) (t : ℝ) :
    (shiftedLeg (orbit f) t + shiftedLeg (orbit f) (-t)) / 2 = shiftedLeg (even f) t := by
  unfold shiftedLeg even
  rw [show -(t - Real.pi / 4) = -t + Real.pi / 4 by ring,
    show -(t + Real.pi / 4) = -t - Real.pi / 4 by ring]
  ring

theorem isoActiveMean_eq (K : ConvexBody) :
    isoActiveMean K = shiftedLeg (centered K) HeptagonIsoCalibration.active := by
  unfold isoActiveMean isoPlusSamples isoMinusSamples
  rw [sampleMean_shiftedLeg, sampleMean_shiftedLeg, shiftedLeg_even_pair, even_centeredSupport]

theorem folded_shiftedLeg {f : ℝ → ℝ}
    (he : ∀ t, f (-t) = f t) (hp : Function.Periodic f (2 * heptagonP))
    (ha : ∀ t, f (t + heptagonP) = -f t) :
    shiftedLeg f HeptagonIsoCalibration.active =
      Real.sqrt 2 * f HeptagonIsoCalibration.active - f (HeptagonIsoCalibration.node 0) +
        f (HeptagonIsoCalibration.node 2) := by
  have hm := hp (HeptagonIsoCalibration.active - Real.pi / 4)
  have em : HeptagonIsoCalibration.active - Real.pi / 4 + 2 * heptagonP =
      HeptagonIsoCalibration.active + heptagonL / 2 := by unfold heptagonP heptagonL; ring
  rw [em] at hm
  have hp' := hp (HeptagonIsoCalibration.node 0)
  have ep : HeptagonIsoCalibration.node 0 + 2 * heptagonP =
      HeptagonIsoCalibration.active + Real.pi / 4 := by
    simp [HeptagonIsoCalibration.node, heptagonP, heptagonL]
    ring
  rw [ep] at hp'
  have href := ha (-HeptagonIsoCalibration.node 2)
  have er : -HeptagonIsoCalibration.node 2 + heptagonP =
      HeptagonIsoCalibration.active + heptagonL / 2 := by
    simp [HeptagonIsoCalibration.node, heptagonP, heptagonL]
    ring
  rw [er, he] at href
  rw [shiftedLeg, ← hm, href, hp']
  ring

theorem isoActiveMean_folded (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    isoActiveMean K =
      Real.sqrt 2 * centered K HeptagonIsoCalibration.active - centered K (HeptagonIsoCalibration.node 0) +
        centered K (HeptagonIsoCalibration.node 2) := by
  rw [isoActiveMean_eq]
  exact folded_shiftedLeg (centered_even K) (centered_periodic K) (centered_half_period K hw)

private theorem node_mem_sector (j : Fin 3) : HeptagonIsoCalibration.node j ∈ Icc 0 heptagonL := by
  obtain ⟨h₀, h₀₁, h₁₂, h₂⟩ := HeptagonIsoCalibration.node_order
  fin_cases j
  · exact ⟨h₀.le, (h₀₁.trans (h₁₂.trans h₂)).le⟩
  · exact ⟨(h₀.trans h₀₁).le, (h₁₂.trans h₂).le⟩
  · exact ⟨(h₀.trans (h₀₁.trans h₁₂)).le, h₂.le⟩

theorem iso_reference_folded :
    Real.sqrt 2 * HeptagonCalibration.reference HeptagonIsoCalibration.active -
      HeptagonCalibration.reference (HeptagonIsoCalibration.node 0) +
        HeptagonCalibration.reference (HeptagonIsoCalibration.node 2) = heptagonIsoscelesOscillation := by
  have href := HeptagonIsosceles.f_half_period (-HeptagonIsoCalibration.node 2)
  have er : -HeptagonIsoCalibration.node 2 + heptagonP =
      HeptagonIsoCalibration.active + heptagonL / 2 := by
    simp [HeptagonIsoCalibration.node, heptagonP, heptagonL]
    ring
  rw [er, HeptagonIsosceles.f_even] at href
  have h := HeptagonIsoCalibration.active_attains
  unfold HeptagonIsosceles.g at h
  rw [href] at h
  have ht := reference_centered_on_sector (node_mem_sector 1)
  have h0 := reference_centered_on_sector (node_mem_sector 0)
  have h2 := reference_centered_on_sector (node_mem_sector 2)
  change HeptagonIsosceles.s * HeptagonIsosceles.f (HeptagonIsoCalibration.node 1) -
    HeptagonIsosceles.f (HeptagonIsoCalibration.node 0) -
      -HeptagonIsosceles.f (HeptagonIsoCalibration.node 2) = _ at h
  rw [ht, h0, h2] at h
  rw [show HeptagonIsoCalibration.node 1 = HeptagonIsoCalibration.active by rfl] at h
  simpa only [HeptagonIsosceles.s, sub_neg_eq_add] using h

theorem isoActiveMean_green (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    isoActiveMean K = heptagonIsoscelesOscillation - Real.sqrt 2 *
      ∫ u in (0 : ℝ)..heptagonL, HeptagonIsoCalibration.W u * density K u := by
  have hg (j : Fin 3) := green_representation K hw (node_mem_sector j)
  have hg₁ := hg 1
  rw [show HeptagonIsoCalibration.node 1 = HeptagonIsoCalibration.active by rfl] at hg₁
  have hi (j : Fin 3) : IntervalIntegrable
      (fun u => HeptagonCalibration.green (HeptagonIsoCalibration.node j) u * density K u)
        volume 0 heptagonL := (density_intervalIntegrable K hw _ _).continuousOn_mul
          (HeptagonCalibration.green_continuous _).continuousOn
  have hint : (∫ u in (0 : ℝ)..heptagonL, HeptagonIsoCalibration.W u * density K u) =
      ((Real.sqrt 2 * ∫ u in (0 : ℝ)..heptagonL,
          HeptagonCalibration.green (HeptagonIsoCalibration.node 1) u * density K u) -
        (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.green (HeptagonIsoCalibration.node 0) u * density K u) +
        ∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.green (HeptagonIsoCalibration.node 2) u * density K u) /
          Real.sqrt 2 := by
    rw [show HeptagonIsoCalibration.node 1 = HeptagonIsoCalibration.active by rfl]
    have hi₁ := hi 1
    rw [show HeptagonIsoCalibration.node 1 = HeptagonIsoCalibration.active by rfl] at hi₁
    simp only [HeptagonIsoCalibration.W, HeptagonIsosceles.s, div_mul_eq_mul_div, sub_mul, add_mul, mul_assoc]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (hi₁.const_mul _ |>.sub (hi 0)) (hi 2),
      intervalIntegral.integral_sub (hi₁.const_mul _) (hi 0), intervalIntegral.integral_const_mul]
  rw [isoActiveMean_folded K hw, centered_eq_reference_add, centered_eq_reference_add,
    centered_eq_reference_add, hg₁, hg 0, hg 2, hint, ← iso_reference_folded]
  rw [show HeptagonIsoCalibration.node 1 = HeptagonIsoCalibration.active by rfl]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  <;> ring

theorem isoActiveMean_lower (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    heptagonIsoscelesOscillation - (3 * Real.pi * Real.sqrt 2 / 560) * ActualRecovery.seventhDefect K ≤
      isoActiveMean K := by
  have h := HeptagonIsoCalibration.weighted_slope (density K)
    (density_intervalIntegrable K hw 0 heptagonL) (fun u _ => (density_bounds K hw u).1)
  rw [← seventhDefect_eq_density K hw] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
  rw [isoActiveMean_green K hw]
  nlinarith only [hm]

theorem isoscelesAmplitude_lower (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    heptagonIsoscelesOscillation - (3 * Real.pi * Real.sqrt 2 / 560) * ActualRecovery.seventhDefect K ≤
      isoscelesAmplitude K := by
  have h := isoActiveMean_lower K hw
  have hs := isoSpread_nonneg K hw
  unfold isoSpread at hs
  linarith

theorem isoSpread_le (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    isoSpread K ≤ isoscelesAmplitude K - heptagonIsoscelesOscillation +
      (3 * Real.pi * Real.sqrt 2 / 560) * ActualRecovery.seventhDefect K := by
  unfold isoSpread
  linarith [isoActiveMean_lower K hw]

theorem isoActiveMean_absolute (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    |isoActiveMean K - heptagonIsoscelesOscillation| ≤
      (101 / 100 : ℝ) * Real.sqrt 2 *
        ∫ u in (0 : ℝ)..heptagonL, (heptagonL - u) * density K u := by
  have h := HeptagonIsoCalibration.weighted_absolute (density K)
    (density_intervalIntegrable K hw 0 heptagonL) (fun u _ => (density_bounds K hw u).1)
  rw [isoActiveMean_green K hw]
  have he (x y : ℝ) : (x - Real.sqrt 2 * y) - x = -(Real.sqrt 2 * y) := by ring
  rw [he, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hm := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
  nlinarith only [hm]

theorem iso_calibration_identity (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    28 * (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.reference u * density K u) +
      (2 * heptagonArea / (Real.sqrt 2 * HeptagonIsoCalibration.H)) *
        (isoscelesAmplitude K - heptagonIsoscelesOscillation) =
      28 * (∫ u in (0 : ℝ)..heptagonL, HeptagonIsoCalibration.calibration u * density K u) +
        (2 * heptagonArea / (Real.sqrt 2 * HeptagonIsoCalibration.H)) * isoSpread K := by
  have hiR := (density_intervalIntegrable K hw 0 heptagonL).continuousOn_mul
    (show Continuous HeptagonCalibration.reference by unfold HeptagonCalibration.reference; fun_prop).continuousOn
  have hiW := (density_intervalIntegrable K hw 0 heptagonL).continuousOn_mul
    HeptagonIsoCalibration.W_continuous.continuousOn
  have hq : (∫ u in (0 : ℝ)..heptagonL, HeptagonIsoCalibration.calibration u * density K u) =
      (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.reference u * density K u) -
        HeptagonIsoCalibration.factor *
          ∫ u in (0 : ℝ)..heptagonL, HeptagonIsoCalibration.W u * density K u := by
    simp only [HeptagonIsoCalibration.calibration, sub_mul, mul_assoc]
    rw [intervalIntegral.integral_sub hiR (hiW.const_mul _), intervalIntegral.integral_const_mul]
  rw [hq, isoSpread, isoActiveMean_green K hw]
  unfold HeptagonIsoCalibration.factor
  field_simp [ne_of_gt HeptagonIsoCalibration.H_pos,
    ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  <;> ring

theorem iso_weighted_local_calibration (K : ConvexBody) (hw : HasConstantWidth K.carrier 1) :
    (7 / 5 : ℝ) * (∫ u in (0 : ℝ)..heptagonL, (heptagonL - u) * density K u) +
      (2 * heptagonArea / (Real.sqrt 2 * HeptagonIsoCalibration.H)) * isoSpread K ≤
      28 * (∫ u in (0 : ℝ)..heptagonL, HeptagonCalibration.reference u * density K u) +
        (2 * heptagonArea / (Real.sqrt 2 * HeptagonIsoCalibration.H)) *
          (isoscelesAmplitude K - heptagonIsoscelesOscillation) := by
  have h := HeptagonIsoCalibration.weighted_calibration (density K)
    (density_intervalIntegrable K hw 0 heptagonL) (fun u _ => (density_bounds K hw u).1)
  rw [iso_calibration_identity K hw]
  linarith

end Linderholm.DihedralAverage
