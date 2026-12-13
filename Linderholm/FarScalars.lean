/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.FarSpectral

/-!
# Secants for the farther exclusion

The two area envelopes meet exactly at their common threshold. Their
secants have slope at most 4/5, while the isosceles required deficit has
slope at least 9/10. These rational margins replace all derivative checks.

-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.FarScalars

open FarSpectral SpectralEnvelope AspectDescent

def required (G : ℝ) : ℝ := Real.pi / 4 - (SupportModel.legMean - G) ^ 2 / (2 * Far.c₀)
def balanceAmplitude (ε : ℝ) : ℝ := xValue ε ^ 2 / 160

theorem sqrt_two_bounds : (7 / 5 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 3 / 2 := by
  constructor <;>
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem pi_upper : Real.pi ≤ (22 / 7 : ℝ) := by
  have h := Far.pi_enclosure.2
  norm_num [Far.pHi] at h
  linarith

theorem slope_upper : FarSpectral.slope ≤ (26 : ℝ) := by
  unfold FarSpectral.slope
  apply (div_le_iff₀ Real.pi_pos).mpr
  have hs := Far.sqrt_two_enclosure.2
  have hp := Far.pi_enclosure.1
  norm_num [Far.sHi, Far.pLo] at hs hp
  linarith

theorem eta_nonneg : 0 ≤ amplitudeSlope := by
  have hs : 0 ≤ Real.sqrt 2 - 1 := by linarith [sqrt_two_bounds.1]
  unfold amplitudeSlope
  positivity

theorem eta_upper : amplitudeSlope ≤ (11 / 56 : ℝ) := by
  have hp := mul_le_mul pi_upper (show Real.sqrt 2 - 1 ≤ (1 / 2 : ℝ) by linarith [sqrt_two_bounds.2])
    (by linarith [sqrt_two_bounds.1] : 0 ≤ Real.sqrt 2 - 1) (by norm_num : (0 : ℝ) ≤ 22 / 7)
  unfold amplitudeSlope
  nlinarith

theorem quadratic_weight_upper : 7 * Real.pi * (2 - Real.sqrt 2) ≤ (66 / 5 : ℝ) := by
  have hd : 0 ≤ 2 - Real.sqrt (2 : ℝ) := by linarith [sqrt_two_bounds.2]
  have h := mul_le_mul pi_upper (show 2 - Real.sqrt 2 ≤ (3 / 5 : ℝ) by linarith [sqrt_two_bounds.1])
    hd (by norm_num : (0 : ℝ) ≤ 22 / 7)
  nlinarith

theorem critical_bounds : (3 / 500 : ℝ) ≤ criticalAmplitude ∧ criticalAmplitude ≤ 9 / 1000 := by
  have hspos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hslo := Far.sqrt_two_enclosure.1
  have hshi := Far.sqrt_two_enclosure.2
  norm_num [Far.sLo, Far.sHi] at hslo hshi
  unfold criticalAmplitude
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 112 * Real.sqrt 2)).mpr
    linarith
  · apply (div_le_iff₀ (by positivity : 0 < 112 * Real.sqrt 2)).mpr
    linarith

theorem x_bounds {ε : ℝ} (he : ε ∈ Icc (1 / 6 : ℝ) (2 / 5)) :
    0 ≤ xValue ε ∧ xValue ε ≤ 47 / 100 := by
  have hp0 := Real.pi_pos
  have hpLo := Far.pi_enclosure.1
  have hpHi := Far.pi_enclosure.2
  have hLo : (2 / 5 : ℝ) ≤ 2 / Real.pi := by
    apply (le_div_iff₀ hp0).mpr
    norm_num [Far.pHi] at hpHi
    linarith
  have hHi : 2 / Real.pi ≤ (47 / 100 : ℝ) + 1 / 6 := by
    apply (div_le_iff₀ hp0).mpr
    norm_num [Far.pLo] at hpLo
    linarith
  unfold xValue
  constructor <;> linarith [he.1, he.2]

theorem balance_bounds {ε : ℝ} (he : ε ∈ Icc (1 / 6 : ℝ) (2 / 5)) :
    0 ≤ balanceAmplitude ε ∧ balanceAmplitude ε ≤ criticalAmplitude := by
  have hx := x_bounds he
  have hsq := Analytic.square_monotone hx.1 hx.2
  constructor
  · unfold balanceAmplitude
    positivity
  · unfold balanceAmplitude
    linarith [critical_bounds.1]

theorem low_monotone {ε u v : ℝ} (he : 0 ≤ ε) (hu : 0 ≤ u) (huv : u ≤ v) :
    low ε u ≤ low ε v := by
  have hk := FarSpectral.slope_nonneg
  have hv : 0 ≤ v := hu.trans huv
  have harg0 : 0 ≤ Real.sqrt 2 * ε + FarSpectral.slope * u := by
    positivity
  have harg : Real.sqrt 2 * ε + FarSpectral.slope * u ≤
      Real.sqrt 2 * ε + FarSpectral.slope * v := by
    nlinarith [FarSpectral.slope_nonneg]
  have hsq := Analytic.square_monotone harg0 harg
  have hterm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 9 * Real.pi / 2240 by positivity)
  have hlin := mul_le_mul_of_nonneg_left huv eta_nonneg
  unfold low
  linarith

theorem common_coefficient_upper {ε u v : ℝ}
    (he0 : 0 ≤ ε) (he1 : ε ≤ 2 / 5) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 9 / 1000) :
    (9 * Real.pi * FarSpectral.slope / 2240) *
      (2 * Real.sqrt 2 * ε + FarSpectral.slope * (u + v)) ≤
      (9 * (22 / 7 : ℝ) * 26 / 2240) * (6 / 5 + 26 * (18 / 1000)) := by
  have hv0 := hu.trans huv
  have hsum0 : 0 ≤ u + v := by linarith
  have hsum : u + v ≤ (18 / 1000 : ℝ) := by linarith
  have hsprod := mul_le_mul sqrt_two_bounds.2 he1 he0 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hkprod := mul_le_mul slope_upper hsum hsum0 (by norm_num : (0 : ℝ) ≤ 26)
  have hinner : 2 * Real.sqrt 2 * ε + FarSpectral.slope * (u + v) ≤
      (6 / 5 : ℝ) + 26 * (18 / 1000) := by nlinarith
  have hinner0 : 0 ≤ 2 * Real.sqrt 2 * ε + FarSpectral.slope * (u + v) := by
    have hk := FarSpectral.slope_nonneg
    positivity
  have hpk := mul_le_mul pi_upper slope_upper FarSpectral.slope_nonneg (by norm_num : (0 : ℝ) ≤ 22 / 7)
  have houter : 9 * Real.pi * FarSpectral.slope / 2240 ≤
      9 * (22 / 7 : ℝ) * 26 / 2240 := by nlinarith
  exact mul_le_mul houter hinner hinner0 (by norm_num)

theorem low_secant {ε u v : ℝ}
    (he0 : 0 ≤ ε) (he1 : ε ≤ 2 / 5) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 9 / 1000) :
    low ε v - low ε u ≤ (4 / 5) * (v - u) := by
  have hc := common_coefficient_upper he0 he1 hu huv hv
  have hcoef : (9 * Real.pi * FarSpectral.slope / 2240) *
      (2 * Real.sqrt 2 * ε + FarSpectral.slope * (u + v)) + amplitudeSlope ≤ (4 / 5 : ℝ) := by
    linarith [eta_upper]
  have h := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr huv)
  have heq : low ε v - low ε u = (v - u) *
      ((9 * Real.pi * FarSpectral.slope / 2240) *
        (2 * Real.sqrt 2 * ε + FarSpectral.slope * (u + v)) + amplitudeSlope) := by
    unfold low
    ring
  rw [heq]
  nlinarith

theorem high_secant {ε u v : ℝ}
    (he0 : 0 ≤ ε) (he1 : ε ≤ 2 / 5) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 9 / 1000) :
    high ε v - high ε u ≤ (4 / 5) * (v - u) := by
  have hc := common_coefficient_upper he0 he1 hu huv hv
  have hsum0 : 0 ≤ u + v := by linarith
  have hsum : u + v ≤ (18 / 1000 : ℝ) := by linarith
  have hquad := mul_le_mul quadratic_weight_upper hsum hsum0 (by norm_num : (0 : ℝ) ≤ 66 / 5)
  have hcoef : (9 * Real.pi * FarSpectral.slope / 2240) *
      (2 * Real.sqrt 2 * ε + FarSpectral.slope * (u + v)) +
        7 * Real.pi * (2 - Real.sqrt 2) * (u + v) ≤ (4 / 5 : ℝ) := by linarith
  have h := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr huv)
  have heq : high ε v - high ε u = (v - u) *
      ((9 * Real.pi * FarSpectral.slope / 2240) *
        (2 * Real.sqrt 2 * ε + FarSpectral.slope * (u + v)) +
          7 * Real.pi * (2 - Real.sqrt 2) * (u + v)) := by
    unfold high
    ring
  rw [heq]
  nlinarith

theorem required_secant {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 9 / 1000) :
    (9 / 10) * (v - u) ≤ required v - required u := by
  have hc := Far.c₀_pos
  have hs : (7 / 5 : ℝ) ≤ Real.sqrt 2 := sqrt_two_bounds.1
  have hcoef : (9 / 10 : ℝ) ≤ (2 + Real.sqrt 2 - u - v) / (2 * Far.c₀) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Far.c₀)).mpr
    unfold Far.c₀
    nlinarith
  have h := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr huv)
  have heq : required v - required u = (v - u) *
      ((2 + Real.sqrt 2 - u - v) / (2 * Far.c₀)) := by
    unfold required SupportModel.legMean
    ring
  rw [heq]
  nlinarith

theorem envelopes_meet (ε : ℝ) : low ε criticalAmplitude = high ε criticalAmplitude := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt (2 : ℝ) ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hs2]
  have hs4 : Real.sqrt (2 : ℝ) ^ 4 = 4 := by
    nlinarith [sq_nonneg (Real.sqrt (2 : ℝ) ^ 2 - 2),
      congrArg (fun q : ℝ => q ^ 2) hs2]
  unfold low high criticalAmplitude invisibleCap amplitudeSlope
  field_simp [hs]
  ring_nf
  simp only [hs2, hs3, hs4]
  ring

theorem gap_le_at_balance {ε G : ℝ} (he : ε ∈ Icc (1 / 6 : ℝ) (2 / 5))
    (hG0 : balanceAmplitude ε ≤ G) (hG1 : G ≤ 9 / 1000) :
    (if G ≤ criticalAmplitude then low ε G else high ε G) - required G ≤
      low ε (balanceAmplitude ε) - required (balanceAmplitude ε) := by
  have hb := balance_bounds he
  have he0 : 0 ≤ ε := by linarith [he.1]
  by_cases hG : G ≤ criticalAmplitude
  · rw [if_pos hG]
    have h₁ := low_secant he0 he.2 hb.1 hG0 hG1
    have h₂ := required_secant hb.1 hG0 hG1
    linarith
  · rw [if_neg hG]
    have hGc : criticalAmplitude ≤ G := le_of_lt (lt_of_not_ge hG)
    have h₁ := low_secant he0 he.2 hb.1 hb.2 critical_bounds.2
    have h₂ := high_secant he0 he.2 (by linarith [critical_bounds.1]) hGc hG1
    have h₃ := required_secant hb.1 hG0 hG1
    rw [envelopes_meet] at h₁
    linarith

theorem legMean_eq : SupportModel.legMean = Real.sqrt 2 * mean := by
  unfold SupportModel.legMean mean
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem normalized_square (G : ℝ) :
    (mean - G / Real.sqrt 2) ^ 2 = (SupportModel.legMean - G) ^ 2 / 2 := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : mean - G / Real.sqrt 2 = (SupportModel.legMean - G) / Real.sqrt 2 := by
    rw [legMean_eq]
    field_simp [hs]
  rw [he, div_pow, hs2]

theorem gap_at_balance (ε : ℝ) :
    low ε (balanceAmplitude ε) - required (balanceAmplitude ε) =
      Far.actual Real.pi (Real.sqrt 2) ε := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hc : Far.c₀ ≠ 0 := ne_of_gt Far.c₀_pos
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt (2 : ℝ) ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hs2]
  have hs4 : Real.sqrt (2 : ℝ) ^ 4 = 4 := by
    nlinarith [congrArg (fun q : ℝ => q ^ 2) hs2]
  have hreq : required (balanceAmplitude ε) = Real.pi / 4 -
      (mean - balanceAmplitude ε / Real.sqrt 2) ^ 2 / Far.c₀ := by
    rw [normalized_square]
    unfold required
    ring
  rw [hreq]
  simp only [low, balanceAmplitude, xValue, FarSpectral.slope, invisibleCap, amplitudeSlope,
    Far.actual, Far.actualBase, Far.actualQ₂, Far.actualX, Far.actualInner, Far.q₄, mean]
  field_simp [Real.pi_ne_zero, hs, hc]
  ring_nf
  simp only [hs2, hs3, hs4]
  ring

end Linderholm.FarScalars
