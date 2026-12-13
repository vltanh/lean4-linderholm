/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.FarScalars

/-!
# A single rational split for the seventh-deficit tail

For deficit at least 2/5 the two comparison families meet near
G = 373/10^6. A fixed rational split there leaves a margin greater than
1/100000 on each side. Monotonicity is proved by secants; no search over
angles or parameter grid is part of the proof.

-/

@[expose] public section
noncomputable section

namespace Linderholm.TailScalars

open AspectBounds

def splitAmplitude : ℝ := 373 / 1000000
def xCeiling : ℝ := 2 / Far.pLo - 2 / 5
def aCeiling : ℝ := Far.pHi * (2 + Far.sHi) / 3584 +
  9 * Far.pHi * JointHarmonic.energyBound / 2240
def xiCeiling : ℝ := Far.pHi / 240
def etaCeiling : ℝ := Far.pHi * (Far.sHi - 1) / 8
def positivePart (x : ℝ) : ℝ := max (alphaLo * x - kappaHi * splitAmplitude) 0
def numeratorCeiling (x : ℝ) : ℝ := meanHi - positivePart x ^ 2 / (2 * lengthHi)
def smallGap (x : ℝ) : ℝ :=
  aCeiling + xiCeiling * x ^ 2 + etaCeiling * splitAmplitude - Far.pLo / 4 +
    numeratorCeiling x ^ 2 / Far.c₀
def largeGap (G : ℝ) : ℝ :=
  aCeiling + xiCeiling * xCeiling ^ 2 + etaCeiling * G - Far.pLo / 4 +
    (OuterRange.betaCeiling - G) ^ 2 / (2 * Far.c₀)
def highGap : ℝ :=
  9 * Far.pHi * JointHarmonic.energyBound / 2240 + Far.pHi * xCeiling ^ 2 / 240 +
    Far.pHi / 896 + 7 * Far.pHi * (2 - Far.sLo) * (9 / 1000) ^ 2 - Far.pLo / 4 +
      (OuterRange.betaCeiling - 3 / 500) ^ 2 / (2 * Far.c₀)

theorem split_pos : 0 < splitAmplitude := by norm_num [splitAmplitude]
theorem xCeiling_pos : 0 < xCeiling := by norm_num [xCeiling, Far.pLo]
theorem xi_pos : 0 < xiCeiling := by norm_num [xiCeiling, Far.pHi]
theorem eta_nonneg : 0 ≤ etaCeiling := by norm_num [etaCeiling, Far.pHi, Far.sHi]
theorem lengthHi_pos : 0 < lengthHi := by norm_num [lengthHi, meanHi, Far.sHi]
theorem meanHi_nonneg : 0 ≤ meanHi := by norm_num [meanHi, Far.sHi]

theorem positivePart_monotone {x y : ℝ} (hxy : x ≤ y) : positivePart x ≤ positivePart y := by
  apply max_le_max _ (le_refl 0)
  have h := mul_le_mul_of_nonneg_left hxy (show 0 ≤ alphaLo by norm_num [alphaLo])
  linarith

/-- Subtracting a nonnegative offset before taking the positive part can
only decrease the increment of a square on the positive half-line. -/
theorem positivePart_square_increment {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    positivePart y ^ 2 - positivePart x ^ 2 ≤ alphaLo ^ 2 * (y ^ 2 - x ^ 2) := by
  let a := alphaLo
  let c := kappaHi * splitAmplitude
  have ha : 0 ≤ a := by norm_num [a, alphaLo]
  have hc : 0 ≤ c := by norm_num [c, kappaHi, splitAmplitude]
  have hy : 0 ≤ y := hx.trans hxy
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  change max (a * y - c) 0 ^ 2 - max (a * x - c) 0 ^ 2 ≤ a ^ 2 * (y ^ 2 - x ^ 2)
  by_cases hyc : a * y ≤ c
  · rw [max_eq_right (by linarith : a * y - c ≤ 0),
      max_eq_right (by linarith : a * x - c ≤ 0)]
    have hsq := Analytic.square_monotone hx hxy
    have h := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hsq)
    nlinarith
  · have hcy : c ≤ a * y := le_of_lt (lt_of_not_ge hyc)
    rw [max_eq_left (by linarith : 0 ≤ a * y - c)]
    by_cases hxc : a * x ≤ c
    · rw [max_eq_right (by linarith : a * x - c ≤ 0)]
      have h₁ := mul_nonneg (show 0 ≤ c - a * x by linarith)
        (show 0 ≤ c + a * x by positivity)
      have h₂ := mul_nonneg hc (show 0 ≤ a * y - c by linarith)
      nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ a * x - c)]
      have h := mul_nonneg (mul_nonneg ha hc) (sub_nonneg.mpr hxy)
      nlinarith

theorem smallGap_monotone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : smallGap x ≤ smallGap y := by
  let u := positivePart x
  let v := positivePart y
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have huv : u ≤ v := positivePart_monotone hxy
  have hjsq := Analytic.square_monotone hu huv
  have hxsq := Analytic.square_monotone hx hxy
  have hinc := positivePart_square_increment hx hxy
  have hnum : numeratorCeiling x ^ 2 - numeratorCeiling y ^ 2 ≤
      (meanHi / lengthHi) * (v ^ 2 - u ^ 2) := by
    have hn := div_nonneg
      (mul_nonneg (sub_nonneg.mpr hjsq) (add_nonneg (sq_nonneg u) (sq_nonneg v)))
      (show 0 ≤ 4 * lengthHi ^ 2 by positivity)
    have hid : (meanHi / lengthHi) * (v ^ 2 - u ^ 2) -
        (numeratorCeiling x ^ 2 - numeratorCeiling y ^ 2) =
        (v ^ 2 - u ^ 2) * (u ^ 2 + v ^ 2) / (4 * lengthHi ^ 2) := by
      dsimp [u, v]
      unfold numeratorCeiling
      field_simp [ne_of_gt lengthHi_pos]
      <;> ring
    rw [← hid] at hn
    linarith
  have hc := Far.c₀_pos
  have hb := meanHi_nonneg
  have hnumdiv := div_le_div_of_nonneg_right hnum hc.le
  have hincscale := mul_le_mul_of_nonneg_left hinc
    (div_nonneg hb (mul_nonneg lengthHi_pos.le hc.le))
  change meanHi / (lengthHi * Far.c₀) * (v ^ 2 - u ^ 2) ≤
    meanHi / (lengthHi * Far.c₀) * (alphaLo ^ 2 * (y ^ 2 - x ^ 2)) at hincscale
  have hcoef : meanHi * alphaLo ^ 2 / (lengthHi * Far.c₀) ≤ xiCeiling := by
    norm_num [meanHi, lengthHi, alphaLo, xiCeiling, Far.sHi, Far.pHi, Far.c₀]
  have hxscale := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hxsq)
  have he : (meanHi / lengthHi * (v ^ 2 - u ^ 2)) / Far.c₀ =
      meanHi / (lengthHi * Far.c₀) * (v ^ 2 - u ^ 2) := by ring
  rw [he] at hnumdiv
  rw [sub_div] at hnumdiv
  change v ^ 2 - u ^ 2 ≤ alphaLo ^ 2 * (y ^ 2 - x ^ 2) at hinc
  have hchange : meanHi / (lengthHi * Far.c₀) * (alphaLo ^ 2 * (y ^ 2 - x ^ 2)) =
      meanHi * alphaLo ^ 2 / (lengthHi * Far.c₀) * (y ^ 2 - x ^ 2) := by ring
  rw [hchange] at hincscale
  have hbound := hnumdiv.trans (hincscale.trans hxscale)
  unfold smallGap
  linarith only [hbound]

theorem small_endpoint : smallGap xCeiling < -(1 / 100000 : ℝ) := by
  norm_num [smallGap, numeratorCeiling, positivePart, xCeiling, aCeiling,
    xiCeiling, etaCeiling, splitAmplitude, meanHi, lengthHi, alphaLo, kappaHi,
    Far.pLo, Far.pHi, Far.sHi, Far.c₀, JointHarmonic.energyBound, JointHarmonic.amplitudeBound]

theorem small_negative {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ xCeiling) : smallGap x < 0 :=
  lt_of_le_of_lt (smallGap_monotone hx0 hx1) (lt_trans small_endpoint (by norm_num))

theorem largeGap_antitone {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 9 / 1000) : largeGap v ≤ largeGap u := by
  have hcoef : etaCeiling - (2 * OuterRange.betaCeiling - u - v) / (2 * Far.c₀) ≤ 0 := by
    have hc := Far.c₀_pos
    have he : etaCeiling * (2 * Far.c₀) ≤ 2 * OuterRange.betaCeiling - u - v := by
      norm_num [etaCeiling, Far.pHi, Far.sHi, Far.c₀, OuterRange.betaCeiling] at *
      linarith
    have h := (le_div_iff₀ (by positivity : 0 < 2 * Far.c₀)).mpr he
    linarith
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) hcoef
  have hid : largeGap v - largeGap u = (v - u) *
      (etaCeiling - (2 * OuterRange.betaCeiling - u - v) / (2 * Far.c₀)) := by
    unfold largeGap
    ring
  rw [← hid] at h
  linarith

theorem large_endpoint : largeGap splitAmplitude < -(1 / 100000 : ℝ) := by
  norm_num [largeGap, xCeiling, aCeiling, xiCeiling, etaCeiling, splitAmplitude,
    OuterRange.betaCeiling, Far.pLo, Far.pHi, Far.sHi, Far.c₀,
    JointHarmonic.energyBound, JointHarmonic.amplitudeBound]

theorem large_negative {G : ℝ} (hG0 : splitAmplitude ≤ G) (hG1 : G ≤ 9 / 1000) : largeGap G < 0 :=
  lt_of_le_of_lt (largeGap_antitone hG0 hG1) (lt_trans large_endpoint (by norm_num))

theorem high_negative : highGap < -(3 / 1000 : ℝ) := by
  norm_num [highGap, xCeiling, OuterRange.betaCeiling, Far.pLo, Far.pHi, Far.sLo, Far.c₀,
    JointHarmonic.energyBound, JointHarmonic.amplitudeBound]

end Linderholm.TailScalars
