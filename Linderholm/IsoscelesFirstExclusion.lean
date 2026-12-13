/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.IsoscelesFourMode

/-!
# The first actual isosceles proximity exclusion

The deficit gap is a positive weighted sum of squares of affine functions,
plus an affine function. Its convexity follows directly from the variance
identity. A secant proves that it decreases with G on the full rectangle;
three exact rational endpoints exclude epsilon in [7/1000,1/10].

Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.IsoscelesProximity

def stageOneGap (e G : ℝ) : ℝ := stageOneUpper e G - required G
def stageOneG2 : ℝ :=
  (pHi / 2) * (fourWeight 9 * (24 * kHi) ^ 2 + fourWeight 17 * (8 * kHi) ^ 2) +
    1 / (2 * ratioFloor)
def stageOneEG : ℝ :=
  (pHi / 2) * (fourWeight 9 * (4 * (24 * kHi)) + fourWeight 17 * (4 * (8 * kHi)))
def stageOneG1 : ℝ := etaHi - betaHi / ratioFloor

theorem stageOne_secant_identity (e u v : ℝ) :
    stageOneGap e v - stageOneGap e u =
      (v - u) * (stageOneG2 * (u + v) + stageOneEG * e + stageOneG1) := by
  unfold stageOneGap stageOneUpper required stageOneG2 stageOneEG stageOneG1
  ring

theorem stageOne_secant_upper :
    0 ≤ stageOneG2 ∧ 0 ≤ stageOneEG ∧
      stageOneG2 * (2 / 500) + stageOneEG * (1 / 10) + stageOneG1 < 0 := by
  norm_num [stageOneG2, stageOneEG, stageOneG1, fourWeight, kHi, pHi,
    etaHi, sHi, betaHi, ratioFloor]

theorem stageOne_antitone {e u v : ℝ} (he : e ≤ 1 / 10) (huv : u ≤ v) (hv : v ≤ 1 / 500) :
    stageOneGap e v ≤ stageOneGap e u := by
  have hc := stageOne_secant_upper
  have hsum : u + v ≤ (2 / 500 : ℝ) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hsum hc.1
  have h2 := mul_le_mul_of_nonneg_left he hc.2.1
  have hcoef : stageOneG2 * (u + v) + stageOneEG * e + stageOneG1 ≤ 0 := by
    linarith [hc.2.2]
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) hcoef
  rw [← stageOne_secant_identity] at h
  linarith

theorem affine_square_chord (a b c e₀ G₀ e₁ G₁ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (a * ((1 - t) * e₀ + t * e₁) + b * ((1 - t) * G₀ + t * G₁) + c) ^ 2 ≤
      (1 - t) * (a * e₀ + b * G₀ + c) ^ 2 + t * (a * e₁ + b * G₁ + c) ^ 2 := by
  convert Analytic.square_chord (a * e₀ + b * G₀ + c) (a * e₁ + b * G₁ + c) t ht0 ht1 using 1
  ring

theorem stageOne_chord (e₀ G₀ e₁ G₁ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    stageOneGap ((1 - t) * e₀ + t * e₁) ((1 - t) * G₀ + t * G₁) ≤
      (1 - t) * stageOneGap e₀ G₀ + t * stageOneGap e₁ G₁ := by
  have h7 := affine_square_chord (-1) 0 mHi e₀ G₀ e₁ G₁ t ht0 ht1
  have h9 := affine_square_chord 2 (24 * kHi) 0 e₀ G₀ e₁ G₁ t ht0 ht1
  have h15 := affine_square_chord 2 0 0 e₀ G₀ e₁ G₁ t ht0 ht1
  have h17 := affine_square_chord 2 (8 * kHi) 0 e₀ G₀ e₁ G₁ t ht0 ht1
  have hleg := affine_square_chord 0 (-1) betaHi e₀ G₀ e₁ G₁ t ht0 ht1
  unfold stageOneGap stageOneUpper required
  norm_num [fourWeight, pHi, ratioFloor] at *
  nlinarith

theorem negative_convex_combination {a b t : ℝ}
    (ha : a < 0) (hb : b < 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * a + t * b < 0 := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr ht1)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right a b) ht0
  have hm : (1 - t) * a + t * b ≤ max a b := by nlinarith
  exact hm.trans_lt (max_lt_iff.mpr ⟨ha, hb⟩)

/-- Restrict a jointly convex gap to any explicitly affine segment. -/
theorem negative_on_affine_segment (F : ℝ → ℝ → ℝ)
    (hF : ∀ e₀ G₀ e₁ G₁ t : ℝ, 0 ≤ t → t ≤ 1 →
      F ((1 - t) * e₀ + t * e₁) ((1 - t) * G₀ + t * G₁) ≤
        (1 - t) * F e₀ G₀ + t * F e₁ G₁)
    (g : ℝ → ℝ)
    (hg : ∀ a b t : ℝ, g ((1 - t) * a + t * b) = (1 - t) * g a + t * g b)
    {a b e : ℝ} (hab : a < b) (he : e ∈ Icc a b)
    (ha : F a (g a) < 0) (hb : F b (g b) < 0) : F e (g e) < 0 := by
  let t := (e - a) / (b - a)
  have hd : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr he.1) hd.le
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    linarith [he.2]
  have hm : (1 - t) * a + t * b = e := by
    dsimp [t]
    field_simp [ne_of_gt hd]
    ring
  have h := hF a (g a) b (g b) t ht0 ht1
  rw [← hg, hm] at h
  exact h.trans_lt (negative_convex_combination ha hb ht0 ht1)

theorem calibrationLine_affine (a b t : ℝ) :
    calibrationLine ((1 - t) * a + t * b) =
      (1 - t) * calibrationLine a + t * calibrationLine b := by
  unfold calibrationLine
  ring

theorem stageOne_left_endpoint : stageOneGap (7 / 1000) (calibrationLine (7 / 1000)) < 0 := by
  norm_num [stageOneGap, stageOneUpper, required, fourWeight, pLo, pHi, sHi, betaHi,
    ratioFloor, mHi, energyHi, kHi, etaHi, calibrationLine, gLo, kappaHi]

theorem stageOne_break_endpoint : stageOneGap calibrationZero 0 < 0 := by
  norm_num [stageOneGap, stageOneUpper, required, fourWeight, pLo, pHi, sHi, betaHi,
    ratioFloor, mHi, energyHi, kHi, etaHi, calibrationZero, gLo, kappaHi]

theorem stageOne_right_endpoint : stageOneGap (1 / 10) 0 < 0 := by
  norm_num [stageOneGap, stageOneUpper, required, fourWeight, pLo, pHi, sHi, betaHi,
    ratioFloor, mHi, energyHi, kHi, etaHi]

theorem stageOne_negative {e G : ℝ} (he : e ∈ Icc (7 / 1000 : ℝ) (1 / 10))
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 500) (hcal : calibrationLine e ≤ G) :
    stageOneGap e G < 0 := by
  by_cases hleft : e ≤ calibrationZero
  · have hbreak : stageOneGap calibrationZero (calibrationLine calibrationZero) < 0 := by
      rw [calibrationLine_zero]
      exact stageOne_break_endpoint
    have hs := negative_on_affine_segment stageOneGap stageOne_chord
      calibrationLine calibrationLine_affine calibrationZero_bounds.1 ⟨he.1, hleft⟩
      stageOne_left_endpoint hbreak
    exact (stageOne_antitone he.2 hcal hG1).trans_lt hs
  · have hs := negative_on_affine_segment stageOneGap stageOne_chord (fun _ => 0)
      (by intro a b t; ring) calibrationZero_bounds.2
      ⟨(lt_of_not_ge hleft).le, he.2⟩ stageOne_break_endpoint stageOne_right_endpoint
    exact (stageOne_antitone he.2 hG0 hG1).trans_lt hs

theorem first_defect_lt (K : ConvexBody) (hw : HasConstantWidth K.carrier 1)
    (hphase : curvatureComplexCoefficient K 1 7 = -(‖curvatureComplexCoefficient K 1 7‖ : ℂ))
    (hcomp : IsoscelesExtremal K isoscelesConstant) :
    ActualRecovery.seventhDefect K < (7 / 1000 : ℝ) := by
  have hG := preliminary_amplitude_lt K hw hcomp
  have he := preliminary_defect_lt K hw hphase hcomp
  have hD := actual_stage_one_upper K hw hphase hG.le
  have hL := required_le K hw hcomp
  have hcal := calibration_line_le K hw
  by_contra hn
  have hlo : (7 / 1000 : ℝ) ≤ ActualRecovery.seventhDefect K := le_of_not_gt hn
  have h := stageOne_negative ⟨hlo, he.le⟩ (isoscelesAmplitude_bounds K hw).1 hG.le hcal
  unfold stageOneGap at h
  linarith

end Linderholm.IsoscelesProximity
