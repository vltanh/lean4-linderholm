/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonGreen
public import Linderholm.HarmonicCellMinima

/-!
# Complete right-triangle Green calibration

The actual active kernel satisfies `0 < W(u) <= (81/500) cos(7*u)`
on the half-open sector. The four pieces are bounded directly by the cubic
sine estimates; a quotient maximum principle is unnecessary. The endpoint
calibrations and harmonic concavity then prove the sharp local coefficient
`11/250` everywhere on the closed sector.

The final integration lemmas apply to every nonnegative integrable density.
Identifying a body's dihedral average with that density remains a separate
representation theorem. Uncompiled draft.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Linderholm.HeptagonCalibration

theorem cosine_complement (u : ℝ) :
    Real.cos (7 * u) = Real.sin (7 * (heptagonL - u)) := by
  rw [show 7 * u = Real.pi / 2 - 7 * (heptagonL - u) by unfold heptagonL; ring,
    Real.cos_pi_div_two_sub]

theorem middle_polynomial {d : ℝ}
    (hd₀ : 6489 / 100000 ≤ d) (hd₁ : d ≤ 10312 / 100000) :
    (92 / 1000 : ℝ) * d + 65 / 1000 + (39 / 1000 : ℝ) ^ 3 / 6 <
      (81 / 500 : ℝ) * (7 * d - (7 * d) ^ 3 / 6) := by
  have hdp : 0 ≤ d := by linarith
  have hd2 : d ^ 2 ≤ (10312 / 100000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hdp hd₁ 2
  have hfactor : 0 ≤ (521 / 500 : ℝ) - (9261 / 1000 : ℝ) *
      (d ^ 2 + d * (6489 / 100000) + (6489 / 100000 : ℝ) ^ 2) := by nlinarith
  have hp := mul_nonneg (sub_nonneg.mpr hd₀) hfactor
  nlinarith

theorem terminal_polynomial {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 65 / 1000) :
    (1092 / 1000 : ℝ) * d < (81 / 500 : ℝ) * (7 * d - (7 * d) ^ 3 / 6) := by
  have hd2 : d ^ 2 ≤ (65 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hd₀.le hd₁ 2
  have hd3 : d ^ 3 ≤ (65 / 1000 : ℝ) ^ 2 * d := by
    nlinarith [mul_le_mul_of_nonneg_right hd2 hd₀.le]
  nlinarith

theorem W_pos {z u : ℝ} (hz : RootSpecification z) (hu₀ : 0 ≤ u) (hu₁ : u < heptagonL) :
    0 < W z u := by
  have hω : 0 < omega z := by linarith [(omega_bounds hz).1]
  have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], hu₁.trans heptagonL_lt_pi_div_two⟩
  by_cases h0 : u ≤ knot z 0
  · rw [W_initial hz h0]
    exact mul_pos hω hc
  have h0' : knot z 0 ≤ u := le_of_not_ge h0
  by_cases h1 : u ≤ knot z 1
  · rw [W_second hz h0' h1]
    have hs : 0 ≤ Real.sin (u - knot z 0) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [(knot_order hz).1, heptagonL_lt_pi_div_two, Real.pi_pos])
    exact add_pos_of_pos_of_nonneg (mul_pos hω hc) (mul_nonneg (cos_alpha_bounds hz).1.le hs)
  have h1' : knot z 1 ≤ u := le_of_not_ge h1
  by_cases h2 : u ≤ knot z 2
  · rw [W_third hz h1' h2]
    have hr : 0 ≤ knot z 2 - u := by linarith
    have hd : 0 < heptagonL - u := by linarith
    have hrd : knot z 2 - u < heptagonL - u := by linarith [(knot_order hz).2.2.2]
    have hs : Real.sin (knot z 2 - u) < Real.sin (heptagonL - u) :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [hu₀, (knot_order hz).2.2.2, heptagonL_lt_pi_div_two]⟩
        ⟨by linarith [Real.pi_pos], by linarith [hu₀, heptagonL_lt_pi_div_two]⟩ hrd
    have hp := Real.sin_pos_of_pos_of_lt_pi hd
      (by linarith [hu₀, heptagonL_lt_pi_div_two, Real.pi_pos])
    have hm := mul_le_mul_of_nonneg_right (terminal_bounds hz).1.le hp.le
    linarith
  · rw [W_terminal hz (le_of_not_ge h2)]
    exact mul_pos (by linarith [(terminal_bounds hz).1])
      (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [hu₀, heptagonL_lt_pi_div_two, Real.pi_pos]))

/-- The corrected active-average constant, proved over every point of the
sector directly from the actual root data. -/
theorem W_upper_strict {z u : ℝ} (hz : RootSpecification z)
    (hu₀ : 0 ≤ u) (hu₁ : u < heptagonL) : W z u < (81 / 500 : ℝ) * Real.cos (7 * u) := by
  have h₀ := knot_bounds hz 0
  have h₁ := knot_bounds hz 1
  have h₂ := knot_bounds hz 2
  norm_num [knotLower, knotUpper] at h₀ h₁ h₂
  have hω := omega_bounds hz
  have hD := terminal_bounds hz
  have hc := cos_alpha_bounds hz
  by_cases hu0 : u ≤ knot z 0
  · rw [W_initial hz hu0]
    have hwu := mul_le_mul_of_nonneg_left (Real.cos_le_one u) (by linarith : 0 ≤ omega z)
    have hu104 : u ≤ 104 / 1000 := by linarith
    have hsquare := pow_le_pow_left₀ hu₀ hu104 2
    have hcos : 1 - (7 * u) ^ 2 / 2 ≤ Real.cos (7 * u) := Real.one_sub_sq_div_two_le_cos
    nlinarith
  have hu0' : knot z 0 ≤ u := le_of_not_ge hu0
  by_cases hu1 : u ≤ knot z 1
  · rw [W_second hz hu0' hu1]
    have hwu := mul_le_mul_of_nonneg_left (Real.cos_le_one u) (by linarith : 0 ≤ omega z)
    have hdiff₀ : 0 ≤ u - knot z 0 := by linarith
    have hdiff₁ : u - knot z 0 ≤ 19 / 1000 := by linarith
    have hs := mul_le_mul_of_nonneg_left (Real.sin_le hdiff₀) hc.1.le
    have hcu := mul_le_mul_of_nonneg_left hdiff₁ hc.1.le
    have hu122 : u ≤ 122 / 1000 := by linarith
    have hsquare := pow_le_pow_left₀ hu₀ hu122 2
    have hcos : 1 - (7 * u) ^ 2 / 2 ≤ Real.cos (7 * u) := Real.one_sub_sq_div_two_le_cos
    nlinarith
  have hu1' : knot z 1 ≤ u := le_of_not_ge hu1
  by_cases hu2 : u ≤ knot z 2
  · rw [W_third hz hu1' hu2, cosine_complement]
    let d := heptagonL - u
    let r := knot z 2 - u
    have hd₀ : 6489 / 100000 ≤ d := by dsimp [d]; linarith [HeptagonRoot.angle_bounds.1]
    have hd₁ : d ≤ 10312 / 100000 := by
      dsimp [d]
      linarith [(knot_complement z).1]
    have hr₀ : 0 ≤ r := by dsimp [r]; linarith
    have hr₁ : r ≤ 39 / 1000 := by dsimp [r]; linarith
    have hdr : d - r ≤ 65 / 1000 := by
      dsimp [d, r]
      linarith [HeptagonRoot.angle_bounds.2]
    have hdpos : 0 ≤ d := by linarith
    have hsind := mul_le_mul_of_nonneg_left (Real.sin_le hdpos) (by linarith : 0 ≤ terminal z)
    have hDmul := mul_le_mul_of_nonneg_right hD.2.le hdpos
    have hsinr := Real.sin_ge_sub_cube hr₀
    have hr3 := pow_le_pow_left₀ hr₀ hr₁ 3
    have hW : terminal z * Real.sin d - Real.sin r ≤
        (92 / 1000 : ℝ) * d + 65 / 1000 + (39 / 1000 : ℝ) ^ 3 / 6 := by nlinarith
    have hsin7 := Real.sin_ge_sub_cube (show 0 ≤ 7 * d by positivity)
    exact hW.trans_lt ((middle_polynomial hd₀ hd₁).trans_le
      (by nlinarith : (81 / 500 : ℝ) * (7 * d - (7 * d) ^ 3 / 6) ≤
        (81 / 500 : ℝ) * Real.sin (7 * d)))
  · have hu2' : knot z 2 ≤ u := le_of_not_ge hu2
    rw [W_terminal hz hu2', cosine_complement]
    let d := heptagonL - u
    have hd₀ : 0 < d := by dsimp [d]; linarith
    have hd₁ : d ≤ 65 / 1000 := by dsimp [d]; linarith [HeptagonRoot.angle_bounds.2]
    have hsd := mul_le_mul_of_nonneg_left (Real.sin_le hd₀.le) (by linarith : 0 ≤ terminal z)
    have hm := mul_le_mul_of_nonneg_right hD.2.le hd₀.le
    have hs7 := Real.sin_ge_sub_cube (show 0 ≤ 7 * d by positivity)
    have hpoly := terminal_polynomial hd₀ hd₁
    nlinarith

theorem W_bounds {z u : ℝ} (hz : RootSpecification z) (hu : u ∈ Icc 0 heptagonL) :
    0 ≤ W z u ∧ W z u ≤ (81 / 500 : ℝ) * Real.cos (7 * u) := by
  rcases hu.2.eq_or_lt with heq | hlt
  · rw [heq, W_at_L hz, cosine_complement]
    simp
  · exact ⟨(W_pos hz hu.1 hlt).le, (W_upper_strict hz hu.1 hlt).le⟩

theorem calibration_gt_neg_half {z u : ℝ} (hz : RootSpecification z)
    (hu : u ∈ Icc 0 heptagonL) : -(1 / 2 : ℝ) < calibration z u := by
  obtain ⟨hW₀, hW₁⟩ := W_bounds hz hu
  have hW : W z u ≤ 81 / 500 := by nlinarith [Real.cos_le_one (7 * u)]
  have hf := factor_bounds hz
  have hprod : calibrationFactor z * W z u ≤ (46 / 1000 : ℝ) * (81 / 500) :=
    mul_le_mul hf.2.le hW hW₀ (by norm_num)
  unfold calibration
  linarith [reference_nonneg hu]

def rightEndpoint (z : ℝ) : Fin 4 → ℝ := ![knot z 0, knot z 1, knot z 2, heptagonL]
def harmonicA (z : ℝ) : Fin 4 → ℝ :=
  ![heptagonCircumradius - calibrationFactor z * omega z,
    heptagonCircumradius - calibrationFactor z *
      (omega z - Real.cos (heptagonAlpha z) * Real.sin (knot z 0)),
    heptagonCircumradius - calibrationFactor z *
      (terminal z * Real.sin heptagonL - Real.sin (knot z 2)),
    heptagonCircumradius - calibrationFactor z * terminal z * Real.sin heptagonL]
def harmonicB (z : ℝ) : Fin 4 → ℝ :=
  ![0, -calibrationFactor z * Real.cos (heptagonAlpha z) * Real.cos (knot z 0),
    -calibrationFactor z * (Real.cos (knot z 2) - terminal z * Real.cos heptagonL),
    calibrationFactor z * terminal z * Real.cos heptagonL]

theorem piece_formula {z : ℝ} (hz : RootSpecification z) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (endpoint z j) (rightEndpoint z j)) :
    calibration z u = HarmonicCell.value (-1 / 2) (harmonicA z j) (harmonicB z j) u := by
  fin_cases j
  · rw [calibration, W_initial hz hu.2]
    simp [reference, HarmonicCell.value, harmonicA, harmonicB]
    <;> ring
  · rw [calibration, W_second hz hu.1 hu.2]
    simp [reference, HarmonicCell.value, harmonicA, harmonicB, Real.sin_sub] <;> ring
  · rw [calibration, W_third hz hu.1 hu.2]
    simp [reference, HarmonicCell.value, harmonicA, harmonicB, Real.sin_sub] <;> ring
  · rw [calibration, W_terminal hz hu.1]
    simp [reference, HarmonicCell.value, harmonicA, harmonicB, Real.sin_sub] <;> ring

theorem piece_in_sector {z : ℝ} (hz : RootSpecification z) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (endpoint z j) (rightEndpoint z j)) : u ∈ Icc 0 heptagonL := by
  obtain ⟨h0, h01, h12, h2⟩ := knot_order hz
  fin_cases j <;> dsimp [endpoint, rightEndpoint] at hu <;> constructor <;> linarith [hu.1, hu.2]

theorem piece_nondegenerate {z : ℝ} (hz : RootSpecification z) (j : Fin 4) :
    endpoint z j < rightEndpoint z j := by
  obtain ⟨h0, h01, h12, h2⟩ := knot_order hz
  fin_cases j <;> simp only [endpoint, rightEndpoint] <;> assumption

theorem piece_calibration {z : ℝ} (hz : RootSpecification z) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Icc (endpoint z j) (rightEndpoint z j)) :
    (11 / 250 : ℝ) * (heptagonL - u) ≤ calibration z u := by
  have hne := piece_nondegenerate hz j
  have hl : endpoint z j ∈ Icc (endpoint z j) (rightEndpoint z j) := ⟨le_rfl, hne.le⟩
  have hr : rightEndpoint z j ∈ Icc (endpoint z j) (rightEndpoint z j) := ⟨hne.le, le_rfl⟩
  rw [piece_formula hz j hu]
  apply HarmonicCell.affine_lower_of_endpoints hne hu
  · intro v hv
    rw [← piece_formula hz j hv]
    simpa only [neg_div] using (calibration_gt_neg_half hz (piece_in_sector hz j hv)).le
  · rw [← piece_formula hz j hl]
    exact (calibration_at_endpoint hz j).le
  · rw [← piece_formula hz j hr]
    fin_cases j
    · exact (calibration_at_endpoint hz 1).le
    · exact (calibration_at_endpoint hz 2).le
    · exact (calibration_at_endpoint hz 3).le
    · simp [rightEndpoint, calibration_at_L hz]

/-- The complete actual right-triangle local calibration, including every
switch and the vanishing endpoint. -/
theorem calibration_lower {z u : ℝ} (hz : RootSpecification z)
    (hu : u ∈ Icc 0 heptagonL) :
    (11 / 250 : ℝ) * (heptagonL - u) ≤ calibration z u := by
  by_cases h0 : u ≤ knot z 0
  · exact piece_calibration hz 0 ⟨hu.1, h0⟩
  have h0' : knot z 0 ≤ u := le_of_not_ge h0
  by_cases h1 : u ≤ knot z 1
  · exact piece_calibration hz 1 ⟨h0', h1⟩
  have h1' : knot z 1 ≤ u := le_of_not_ge h1
  by_cases h2 : u ≤ knot z 2
  · exact piece_calibration hz 2 ⟨h1', h2⟩
  · exact piece_calibration hz 3 ⟨le_of_not_ge h2, hu.2⟩

theorem weighted_slope {z : ℝ} (hz : RootSpecification z) (v : ℝ → ℝ)
    (hv : IntervalIntegrable v volume 0 heptagonL)
    (hv₀ : ∀ u ∈ Icc 0 heptagonL, 0 ≤ v u) :
    (∫ u in 0..heptagonL, W z u * v u) ≤
      (81 * Real.pi / 14000) *
        ((28 / Real.pi) * ∫ u in 0..heptagonL, Real.cos (7 * u) * v u) := by
  have hW := hv.continuousOn_mul (W_continuous z).continuousOn
  have hc : Continuous (fun u : ℝ => (81 / 500 : ℝ) * Real.cos (7 * u)) := by fun_prop
  have hcv := hv.continuousOn_mul hc.continuousOn
  have h := intervalIntegral.integral_mono_on heptagonL_pos.le hW hcv
    (fun u hu => mul_le_mul_of_nonneg_right (W_bounds hz hu).2 (hv₀ u hu))
  have he : (∫ u in 0..heptagonL, (81 / 500 : ℝ) * Real.cos (7 * u) * v u) =
      (81 / 500 : ℝ) * ∫ u in 0..heptagonL, Real.cos (7 * u) * v u := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [he] at h
  have hconstant : (81 * Real.pi / 14000) * (28 / Real.pi) = (81 / 500 : ℝ) := by
    field_simp [ne_of_gt Real.pi_pos]
    <;> ring
  simpa only [← mul_assoc, hconstant] using h

theorem weighted_calibration {z : ℝ} (hz : RootSpecification z) (v : ℝ → ℝ)
    (hv : IntervalIntegrable v volume 0 heptagonL)
    (hv₀ : ∀ u ∈ Icc 0 heptagonL, 0 ≤ v u) :
    (11 / 250 : ℝ) * (∫ u in 0..heptagonL, (heptagonL - u) * v u) ≤
      ∫ u in 0..heptagonL, calibration z u * v u := by
  have hq := hv.continuousOn_mul (calibration_continuous z).continuousOn
  have hc : Continuous (fun u : ℝ => (11 / 250 : ℝ) * (heptagonL - u)) := by fun_prop
  have hcv := hv.continuousOn_mul hc.continuousOn
  have h := intervalIntegral.integral_mono_on heptagonL_pos.le hcv hq
    (fun u hu => mul_le_mul_of_nonneg_right (calibration_lower hz hu) (hv₀ u hu))
  simpa only [mul_assoc, intervalIntegral.integral_const_mul] using h

end Linderholm.HeptagonCalibration
