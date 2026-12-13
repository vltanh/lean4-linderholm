/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.SpectralEnvelope

/-!
# Two global area envelopes

The estimates in this file concern the area of an arbitrary actual body of
width one. The first retains only the visible support energy. The second
completes a square in the invisible energy in the full spectral estimate.
All sums are infinite; no finite Fourier support is assumed.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate

namespace Linderholm.SpectralEnvelope

theorem invisibleWeight_le_energy_div (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    invisibleWeight K ≤ invisibleEnergy K / 48 := by
  have hpoint : ∀ m : ℤ, frequencyWeight K (8 * m + 1) ≤
      ‖curvatureCoefficient K (8 * m + 1)‖ ^ 2 / 48 := by
    intro m
    by_cases hm : m = 0
    · subst m
      simp [frequencyWeight, curvatureCoefficient,
        RealFourier.centered_curvature_first_zero K hw]
    · have hr : 8 * m + 1 ≤ (-7 : ℤ) ∨ 9 ≤ 8 * m + 1 := by omega
      have hd : (48 : ℝ) ≤ ((8 * m + 1 : ℤ) : ℝ) ^ 2 - 1 := by
        rcases hr with hr | hr
        · have h : ((8 * m + 1 : ℤ) : ℝ) ≤ -7 := by exact_mod_cast hr
          nlinarith
        · have h : (9 : ℝ) ≤ ((8 * m + 1 : ℤ) : ℝ) := by exact_mod_cast hr
          nlinarith
      unfold frequencyWeight
      apply (div_le_iff₀ (by linarith [hd])).mpr
      have h := mul_nonneg (sq_nonneg ‖curvatureCoefficient K (8 * m + 1)‖)
        (show 0 ≤ ((8 * m + 1 : ℤ) : ℝ) ^ 2 - 1 - 48 by linarith)
      nlinarith
  have hc := IntegerResidues.class_summable (curvature_sq_summable K hw) 1
  have hs := Summable.tsum_le_tsum hpoint
    (IntegerResidues.class_summable (frequencyWeight_summable K hw) 1)
    (hc.div_const 48)
  rw [tsum_div_const] at hs
  unfold invisibleWeight invisibleEnergy
  linarith

/-- The coefficient inequality is the square of `c + 24 s`. -/
theorem frequencyWeight_le_quadratic (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) (n : ℤ) :
    frequencyWeight K n ≤ ‖curvatureCoefficient K n‖ ^ 2 / 48 +
      12 * ‖supportCoefficient K n‖ ^ 2 := by
  have hs := sq_nonneg ‖curvatureCoefficient K n + (24 : ℝ) • supportCoefficient K n‖
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, real_inner_smul_right] at hs
  norm_num only [abs_of_nonneg (show (0 : ℝ) ≤ 24 by norm_num)] at hs
  have he := RealFourier.complex_weight_identity K hw n
  change frequencyWeight K n =
    -inner ℝ (supportCoefficient K n) (curvatureCoefficient K n) at he
  rw [real_inner_comm] at he
  linarith

theorem visibleWeight_le_quadratic (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    visibleWeight K ≤ visibleEnergy K / 48 + 12 * VisibleSupport.supportEnergy K := by
  have hc := IntegerResidues.class_summable (curvature_sq_summable K hw) 3
  have hf := IntegerResidues.class_summable (support_sq_summable K hw) 3
  have hu := (hc.hasSum.div_const 48).add (hf.hasSum.mul_left 12)
  have h := Summable.tsum_le_tsum (fun m => frequencyWeight_le_quadratic K hw (8 * m + 3))
    (IntegerResidues.class_summable (frequencyWeight_summable K hw) 3) hu.summable
  rw [hu.tsum_eq] at h
  unfold visibleWeight visibleEnergy VisibleSupport.supportEnergy
  simp only [supportCoefficient] at h
  linarith

theorem coarse_area_envelope_sharp (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    areaDeficit K 1 ≤ Real.pi / 192 +
      (3 * Real.pi / 2) * (2 - Real.sqrt 2) * isoscelesAmplitude K ^ 2 := by
  have h1 := invisibleWeight_le_energy_div K hw
  have h2 := visibleWeight_le_quadratic K hw
  have h3 := energy_split_le K hw
  have h4 := VisibleSupport.supportEnergy_le K hw
  have hsum : invisibleWeight K + visibleWeight K ≤
      1 / 96 + 3 * (2 - Real.sqrt 2) * isoscelesAmplitude K ^ 2 := by
    linarith
  have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ Real.pi / 2 by positivity)
  rw [area_deficit_split K hw]
  nlinarith

/-- A global bound suitable for the elementary outer-range exclusion. -/
theorem coarse_area_envelope (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    areaDeficit K 1 ≤ Real.pi / 192 + (3 * Real.pi / 2) * isoscelesAmplitude K ^ 2 := by
  have hs : 1 ≤ Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h := mul_nonneg (show 0 ≤ (3 * Real.pi / 2) * isoscelesAmplitude K ^ 2 by positivity)
    (show 0 ≤ Real.sqrt 2 - 1 by linarith)
  nlinarith [coarse_area_envelope_sharp K hw]

theorem coarse_area_lower (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    Real.pi * (47 / 192 - (3 / 2) * isoscelesAmplitude K ^ 2) ≤ K.area := by
  have h := coarse_area_envelope K hw
  unfold areaDeficit at h
  norm_num at h
  nlinarith

theorem universal_area_lower (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    7 * Real.pi / 32 ≤ K.area := by
  have h := (RealFourier.area_deficit_bounds K hw).2
  unfold areaDeficit at h
  norm_num at h
  linarith

/-- Completing a square discards the invisible-energy cap without
introducing an endpoint condition on the maximizing energy. -/
theorem completed_square_area_envelope (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1) :
    areaDeficit K 1 ≤ 9 * Real.pi * JointHarmonic.energyBound / 2240 +
      Real.pi * seventhEnergy K / 240 + Real.pi / 896 +
      7 * Real.pi * (2 - Real.sqrt 2) * isoscelesAmplitude K ^ 2 := by
  let d : ℝ := 2 - Real.sqrt 2
  let y : ℝ := Real.sqrt (d * (1 / 2 - invisibleEnergy K))
  have hd : 0 < d := by
    dsimp [d]
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hrem : 0 ≤ (1 / 2 : ℝ) - invisibleEnergy K := by
    linarith [energy_split_le K hw, visibleEnergy_nonneg K]
  have hy : y ^ 2 = d * (1 / 2 - invisibleEnergy K) := Real.sq_sqrt (mul_nonneg hd.le hrem)
  have hsq := mul_nonneg Real.pi_pos.le (sq_nonneg (y - 56 * d * isoscelesAmplitude K))
  have hbound : Real.pi * invisibleEnergy K / 448 +
      (Real.pi * isoscelesAmplitude K / 4) * y ≤
      Real.pi / 896 + 7 * Real.pi * d * isoscelesAmplitude K ^ 2 := by
    apply (le_of_mul_le_mul_left _ hd)
    have hid : Real.pi * (y - 56 * d * isoscelesAmplitude K) ^ 2 =
        448 * (d * (Real.pi / 896 + 7 * Real.pi * d * isoscelesAmplitude K ^ 2) -
          d * (Real.pi * invisibleEnergy K / 448 +
            (Real.pi * isoscelesAmplitude K / 4) * y)) := by
      nlinarith [congrArg (fun q : ℝ => Real.pi * q) hy]
    rw [hid] at hsq
    linarith
  have he := area_envelope_with_energy K hw
  change areaDeficit K 1 ≤ Real.pi * invisibleEnergy K / 448 +
    Real.pi * seventhEnergy K / 240 + 9 * Real.pi * JointHarmonic.energyBound / 2240 +
    (Real.pi * isoscelesAmplitude K / 4) * y at he
  dsimp [d] at hbound
  linarith

end Linderholm.SpectralEnvelope
