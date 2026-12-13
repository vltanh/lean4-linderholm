/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.CoarseEnvelope
public import Linderholm.AspectComparison
public import Linderholm.MiddleConstants

/-!
# Unconditional outer-range exclusions for actual competitors

An actual width-one body whose every containing right triangle has ratio
at least the exact heptagon ratio must have both global comparison
amplitudes below 9/1000. A rational split at 13/100 makes the elementary
exclusion a pair of quadratic inequalities; no mesh or numerical oracle
is used.

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.OuterRange

def ratioFloor : ℝ := 18759 / 10000
def piFloor : ℝ := 314159 / 100000
def betaCeiling : ℝ := 1707107 / 1000000
def amplitudeCutoff : ℝ := 9 / 1000
def areaFloor : ℝ := piFloor * (47 / 192 - (3 / 2) * amplitudeCutoff ^ 2)

theorem piFloor_lt : piFloor < Real.pi := by
  unfold piFloor
  linarith [Real.pi_gt_d6]

theorem beta_le : SupportModel.legMean ≤ betaCeiling := by
  have hs : Real.sqrt (2 : ℝ) ≤ (1414214 / 1000000 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  unfold SupportModel.legMean betaCeiling
  linarith

theorem scalar_small_gap {g : ℝ}
    (hg0 : amplitudeCutoff ≤ g) (hg1 : g ≤ 13 / 100) :
    (betaCeiling - g) ^ 2 / 2 <
      ratioFloor * (piFloor * (47 / 192 - (3 / 2) * g ^ 2)) := by
  have hprod := mul_nonneg (sub_nonneg.mpr hg0) (sub_nonneg.mpr hg1)
  dsimp [amplitudeCutoff, betaCeiling, ratioFloor, piFloor] at *
  nlinarith

theorem scalar_large_gap : (betaCeiling - 13 / 100) ^ 2 / 2 <
    ratioFloor * (7 * piFloor / 32) := by
  norm_num [betaCeiling, ratioFloor, piFloor]

theorem scalar_reflected_gap : (120601 / 100000 - amplitudeCutoff) ^ 2 <
    ratioFloor * areaFloor * (99377 / 100000) := by
  norm_num [ratioFloor, areaFloor, piFloor, amplitudeCutoff]

theorem areaFloor_pos : 0 < areaFloor := by
  norm_num [areaFloor, piFloor, amplitudeCutoff]

/-- The first outer exclusion uses the true attained isosceles comparison
and the all-mode coarse area bound. -/
theorem isosceles_amplitude_lt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {c : ℝ} (hc : ratioFloor ≤ c) (hcomp : RightExtremal K c) :
    isoscelesAmplitude K < amplitudeCutoff := by
  by_contra hG
  have hGlo : amplitudeCutoff ≤ isoscelesAmplitude K := le_of_not_gt hG
  have hG0 := (isoscelesAmplitude_bounds K hw).1
  have hleg := isosceles_minimum_leg_pos K hw
  have hcompare := AspectComparison.isosceles_comparison K hw hcomp
  have hfloor : ratioFloor * K.area ≤
      (SupportModel.legMean - isoscelesAmplitude K) ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_right hc K.area_nonneg).trans hcompare
  by_cases hsmall : isoscelesAmplitude K ≤ 13 / 100
  · have hquad : 0 ≤ (47 / 192 : ℝ) - (3 / 2) * isoscelesAmplitude K ^ 2 := by
      nlinarith
    have harea : piFloor * (47 / 192 - (3 / 2) * isoscelesAmplitude K ^ 2) ≤ K.area :=
      (mul_le_mul_of_nonneg_right piFloor_lt.le hquad).trans
        (SpectralEnvelope.coarse_area_lower K hw)
    have hn : (SupportModel.legMean - isoscelesAmplitude K) ^ 2 ≤
        (betaCeiling - isoscelesAmplitude K) ^ 2 :=
      Analytic.square_monotone hleg.le (sub_le_sub_right beta_le _)
    have h := mul_le_mul_of_nonneg_left harea (show 0 ≤ ratioFloor by norm_num [ratioFloor])
    have hs := scalar_small_gap hGlo hsmall
    linarith
  · have hlarge : (13 / 100 : ℝ) ≤ isoscelesAmplitude K := le_of_lt (lt_of_not_ge hsmall)
    have hn : (SupportModel.legMean - isoscelesAmplitude K) ^ 2 ≤
        (betaCeiling - 13 / 100) ^ 2 :=
      Analytic.square_monotone hleg.le (by linarith [beta_le])
    have harea : 7 * piFloor / 32 ≤ K.area :=
      (by linarith [piFloor_lt] : 7 * piFloor / 32 ≤ 7 * Real.pi / 32).trans
        (SpectralEnvelope.universal_area_lower K hw)
    have h := mul_le_mul_of_nonneg_left harea (show 0 ≤ ratioFloor by norm_num [ratioFloor])
    linarith [scalar_large_gap]

theorem area_gt_floor_of_small_amplitude (K : ConvexBody)
    (hw : HasConstantWidth K.carrier 1)
    (hG : isoscelesAmplitude K < amplitudeCutoff) : areaFloor < K.area := by
  have hG0 := (isoscelesAmplitude_bounds K hw).1
  have hGsq : isoscelesAmplitude K ^ 2 < amplitudeCutoff ^ 2 := by
    have h := mul_pos (sub_pos.mpr hG)
      (show 0 < amplitudeCutoff + isoscelesAmplitude K by
        dsimp [amplitudeCutoff]; linarith)
    nlinarith
  have hp : 0 < Real.pi := Real.pi_pos
  have hdiff := mul_pos hp (sub_pos.mpr hGsq)
  have hq : 0 < (47 / 192 : ℝ) - (3 / 2) * amplitudeCutoff ^ 2 := by
    norm_num [amplitudeCutoff]
  have hpi := mul_lt_mul_of_pos_right piFloor_lt hq
  have hlower := SpectralEnvelope.coarse_area_lower K hw
  unfold areaFloor
  nlinarith

theorem reflected_amplitude_lt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {α c : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (hc : ratioFloor ≤ c) (hmean : SupportModel.numeratorMean α ≤ 120601 / 100000)
    (hs : (99377 / 100000 : ℝ) ≤ Real.sin (2 * α))
    (hcomp : RightExtremal K c) :
    AspectComparison.reflectedAmplitude K α < amplitudeCutoff := by
  have hG := isosceles_amplitude_lt K hw hc hcomp
  have hA := area_gt_floor_of_small_amplitude K hw hG
  have hspos : 0 < Real.sin (2 * α) := lt_of_lt_of_le (by norm_num) hs
  by_contra hM
  have hMlo : amplitudeCutoff ≤ AspectComparison.reflectedAmplitude K α := le_of_not_gt hM
  have hnum := AspectComparison.reflected_minimum_ge_one K hw hα
  have hn : (SupportModel.numeratorMean α - AspectComparison.reflectedAmplitude K α) ^ 2 ≤
      (120601 / 100000 - amplitudeCutoff) ^ 2 :=
    Analytic.square_monotone (by linarith [hnum]) (by linarith)
  have hcomp' := (le_div_iff₀ hspos).mp (AspectComparison.reflected_comparison K hw hα hcomp)
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num [ratioFloor]) hc
  have hca : ratioFloor * areaFloor < c * K.area :=
    (mul_lt_mul_of_pos_left hA (by norm_num [ratioFloor])).trans_le
      (mul_le_mul_of_nonneg_right hc K.area_nonneg)
  have hcas : ratioFloor * areaFloor * (99377 / 100000) <
      c * K.area * Real.sin (2 * α) :=
    (mul_lt_mul_of_pos_right hca (by norm_num)).trans_le
      (mul_le_mul_of_nonneg_left hs (mul_pos hcpos K.area_pos).le)
  linarith [scalar_reflected_gap]

theorem reference_mean_eq (z : ℝ) :
    SupportModel.numeratorMean (heptagonAlpha z) = MiddleConstants.referenceMean z := by
  simp only [SupportModel.numeratorMean, heptagonAlpha, Real.cos_arctan,
    Real.sin_arctan, MiddleConstants.referenceMean, HeptagonRoot.U]
  ring

theorem reference_mean_le {z : ℝ} (hz : RootSpecification z) :
    SupportModel.numeratorMean (heptagonAlpha z) ≤ (120601 / 100000 : ℝ) := by
  have hH := (MiddleConstants.geometry_contained hz 1).2
  have hM := (MiddleConstants.geometry_contained hz 3).2
  change heptagonH z ≤ (MiddleConstants.tightHBox.upper : ℝ) at hH
  change MiddleConstants.referenceAmplitude z ≤ (MiddleConstants.amplitudeBox.upper : ℝ) at hM
  rw [reference_mean_eq]
  unfold MiddleConstants.referenceAmplitude at hM
  norm_num [MiddleConstants.tightHBox, MiddleConstants.amplitudeBox] at hH hM
  linarith

theorem reference_sine_le {z : ℝ} (hz : RootSpecification z) :
    (99377 / 100000 : ℝ) ≤ Real.sin (2 * heptagonAlpha z) := by
  have h := (MiddleConstants.geometry_contained hz 2).1
  change (MiddleConstants.sBox.lower : ℝ) ≤ heptagonS z at h
  norm_num [MiddleConstants.sBox] at h
  exact le_trans (by norm_num) h

theorem reference_ratio_gt {z : ℝ} (hz : RootSpecification z) :
    ratioFloor < rightConstantAt z := by
  have hH := (MiddleConstants.geometry_contained hz 1).1
  have hA := (MiddleConstants.geometry_contained hz 0).2
  have hS := (MiddleConstants.geometry_contained hz 2).2
  change (MiddleConstants.tightHBox.lower : ℝ) ≤ heptagonH z at hH
  change heptagonArea ≤ (MiddleConstants.tightAreaBox.upper : ℝ) at hA
  change heptagonS z ≤ (MiddleConstants.sBox.upper : ℝ) at hS
  have hHlo : (119963289 / 100000000 : ℝ) ≤ heptagonH z := by
    norm_num [MiddleConstants.tightHBox] at hH
    linarith
  have hAhi : heptagonArea ≤ (77194417 / 100000000 : ℝ) := by
    norm_num [MiddleConstants.tightAreaBox] at hA
    linarith
  have hShi : heptagonS z ≤ (99377202 / 100000000 : ℝ) := by
    norm_num [MiddleConstants.sBox] at hS
    linarith
  have hSq := Analytic.square_monotone (by norm_num : (0 : ℝ) ≤ 119963289 / 100000000) hHlo
  have hspos := heptagonS_pos hz.pos
  have hprod := mul_le_mul hAhi hShi hspos.le (by norm_num : (0 : ℝ) ≤ 77194417 / 100000000)
  have hscaled := mul_le_mul_of_nonneg_left hprod (show 0 ≤ ratioFloor by norm_num [ratioFloor])
  have hscalar : ratioFloor * ((77194417 / 100000000) * (99377202 / 100000000)) <
      (119963289 / 100000000 : ℝ) ^ 2 := by norm_num [ratioFloor]
  unfold rightConstantAt
  apply (lt_div_iff₀ (mul_pos heptagonArea_pos hspos)).mpr
  linarith

/-- Both outer restrictions are proved for actual heptagon competitors.
The parameter is the uniquely specified exact root, not a numerical value. -/
theorem actual_outer_exclusions (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    {z : ℝ} (hz : RootSpecification z) (hcomp : RightExtremal K (rightConstantAt z)) :
    isoscelesAmplitude K < 9 / 1000 ∧
      AspectComparison.reflectedAmplitude K (heptagonAlpha z) < 9 / 1000 := by
  have hα : heptagonAlpha z ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr hz.pos, Real.arctan_lt_pi_div_two z⟩
  exact ⟨isosceles_amplitude_lt K hw (reference_ratio_gt hz).le hcomp,
    reflected_amplitude_lt K hw hα (reference_ratio_gt hz).le
      (reference_mean_le hz) (reference_sine_le hz) hcomp⟩

end Linderholm.OuterRange
