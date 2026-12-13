/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonIsoscelesCalibrationData
public import Linderholm.HeptagonCalibration

/-!
# The actual isosceles Green calibration

The four explicit kernel pieces give both the absolute linear envelope and
the seventh-harmonic envelope. Four actual endpoint checks, followed by
harmonic concavity on the closed pieces, give the coefficient `1/20`.
No numerical extremum search, kernel-envelope assumption, or symmetry
assumption on a later input density is used. Uncompiled draft.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Linderholm.HeptagonIsoCalibration

open HeptagonIsosceles
open HeptagonCalibration (green hinge green_left green_right green_jump hinge_of_le hinge_of_ge)

def W (u : ℝ) : ℝ := (s * green active u - green (node 0) u + green (node 2) u) / s
def calibration (u : ℝ) : ℝ := HeptagonCalibration.reference u - factor * W u

theorem W_continuous : Continuous W := by
  unfold W
  exact ((((HeptagonCalibration.green_continuous active).const_mul s).sub
    (HeptagonCalibration.green_continuous (node 0))).add
      (HeptagonCalibration.green_continuous (node 2))).div_const s

theorem calibration_continuous : Continuous calibration := by
  unfold calibration HeptagonCalibration.reference
  exact ((Real.continuous_cos.const_mul heptagonCircumradius).sub continuous_const).sub
    (W_continuous.const_mul factor)

theorem W_jump (u : ℝ) : W u = initial * Real.cos u +
    (1 / s) * hinge (node 0) u - hinge active u - (1 / s) * hinge (node 2) u := by
  unfold W initial
  rw [green_jump, green_jump, green_jump]
  field_simp [ne_of_gt s_pos, ne_of_gt heptagon_cos_pos]
  <;> ring

theorem W_initial {u : ℝ} (hu : u ≤ node 0) : W u = initial * Real.cos u := by
  have h0 : node 0 < active := node_order.2.1
  have h2 : node 0 < node 2 := h0.trans node_order.2.2.1
  rw [W_jump, hinge_of_le hu, hinge_of_le (hu.trans h0.le), hinge_of_le (hu.trans h2.le)]
  ring

theorem W_second {u : ℝ} (hu₀ : node 0 ≤ u) (hu₁ : u ≤ active) :
    W u = initial * Real.cos u + (1 / s) * Real.sin (u - node 0) := by
  rw [W_jump, hinge_of_ge hu₀, hinge_of_le hu₁,
    hinge_of_le (hu₁.trans node_order.2.2.1.le)]
  ring

theorem W_third {u : ℝ} (hu₀ : active ≤ u) (hu₁ : u ≤ node 2) :
    W u = terminal * Real.sin (heptagonL - u) - (1 / s) * Real.sin (node 2 - u) := by
  have h0 : node 0 ≤ u := node_order.2.1.le.trans hu₀
  unfold W terminal
  rw [green_right hu₀, green_right h0, green_left hu₁]
  simp only [Real.sin_sub]
  field_simp [ne_of_gt s_pos, ne_of_gt heptagon_cos_pos]
  <;> ring

theorem W_terminal {u : ℝ} (hu : node 2 ≤ u) : W u = terminal * Real.sin (heptagonL - u) := by
  have ht : active ≤ u := node_order.2.2.1.le.trans hu
  have h0 : node 0 ≤ u := node_order.2.1.le.trans ht
  unfold W terminal
  rw [green_right ht, green_right h0, green_right hu]
  field_simp [ne_of_gt s_pos, ne_of_gt heptagon_cos_pos]
  <;> ring

theorem W_at_L : W heptagonL = 0 := by rw [W_terminal node_order.2.2.2.le]; simp

theorem W_at_endpoint (j : Fin 4) : W (endpoint j) = endpointW j := by
  fin_cases j
  · simpa [endpoint, endpointW] using W_initial node_order.1.le
  · exact W_initial le_rfl
  · rw [show endpoint 2 = active by rfl, W_second node_order.2.1.le le_rfl]
    simp only [endpointW, node]
    rw [show active - (active - heptagonL / 2) = heptagonL / 2 by ring]
    rfl
  · rw [show endpoint 3 = node 2 by rfl, W_terminal le_rfl]
    have h : heptagonL - node 2 = node 0 := by linarith [node_complement]
    rw [h]
    rfl

theorem W_early_bounds {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ active) :
    -(28 / 1000 : ℝ) < W u ∧ W u < 54 / 1000 := by
  have ht := node_bounds 1
  norm_num [nodeLower, nodeUpper, node] at ht
  have hcos₀ : 0 ≤ Real.cos u := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [active_lt_pi_div_two]⟩).le
  have hcos₁ := Real.cos_le_one u
  have hprodₗ := mul_le_mul_of_nonpos_left hcos₁ (show initial ≤ 0 by linarith [initial_bounds.2])
  by_cases hu : u ≤ node 0
  · rw [W_initial hu]
    exact ⟨by nlinarith [initial_bounds.1], by nlinarith [initial_bounds.2]⟩
  · have hu' : node 0 ≤ u := le_of_not_ge hu
    rw [W_second hu' hu₁]
    have hd₀ : 0 ≤ u - node 0 := by linarith
    have hd₁ : u - node 0 ≤ heptagonL / 2 := by dsimp [node]; linarith
    have hs₀ : 0 ≤ Real.sin (u - node 0) := Real.sin_nonneg_of_nonneg_of_le_pi hd₀
      (by linarith [heptagonL_lt_pi_div_two, Real.pi_pos])
    have hs₁ := Real.sin_le hd₀
    have hlo := mul_nonneg (by linarith [inv_s_bounds.1] : 0 ≤ 1 / s) hs₀
    have hupper := mul_le_mul_of_nonneg_left hs₁ (by linarith [inv_s_bounds.1] : 0 ≤ 1 / s)
    have hupper₂ := mul_le_mul_of_nonneg_right inv_s_bounds.2.le hd₀
    have hu160 : u ≤ 160 / 1000 := by linarith
    have hu2 := pow_le_pow_left₀ hu₀ hu160 2
    have hcosLower := Real.one_sub_sq_div_two_le_cos u
    have hinit := mul_le_mul_of_nonneg_right initial_bounds.2.le hcos₀
    constructor
    · nlinarith [initial_bounds.1]
    · nlinarith [HeptagonRoot.angle_bounds.2]

theorem W_late_bounds {u : ℝ} (hu₀ : active ≤ u) (hu₁ : u ≤ heptagonL) :
    0 ≤ W u ∧ W u ≤ (1003 / 1000 : ℝ) * (heptagonL - u) := by
  have hu : 0 ≤ u := active_pos.le.trans hu₀
  have hd : 0 ≤ heptagonL - u := by linarith
  have hsind : 0 ≤ Real.sin (heptagonL - u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [heptagonL_lt_pi_div_two, Real.pi_pos])
  have hsinupper := Real.sin_le hd
  have hD₀ : 0 ≤ terminal := by linarith [terminal_bounds.1]
  have hDmul := mul_le_mul_of_nonneg_left hsinupper hD₀
  have hDupper := mul_le_mul_of_nonneg_right terminal_bounds.2.le hd
  by_cases hu2 : u ≤ node 2
  · rw [W_third hu₀ hu2]
    have hr : 0 ≤ node 2 - u := by linarith
    have hrd : node 2 - u ≤ heptagonL - u := by linarith [node_order.2.2.2]
    have hsinr : 0 ≤ Real.sin (node 2 - u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hr (by linarith [node_order.2.2.2, heptagonL_lt_pi_div_two, Real.pi_pos])
    have hsines : Real.sin (node 2 - u) ≤ Real.sin (heptagonL - u) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [heptagonL_lt_pi_div_two]) hrd
    have hm₁ := mul_le_mul_of_nonneg_right (show 1 / s ≤ 1 by linarith [inv_s_bounds.2]) hsinr
    have hm₂ := mul_le_mul_of_nonneg_right terminal_bounds.1.le hsind
    have hnonneg := mul_nonneg (show 0 ≤ 1 / s by linarith [inv_s_bounds.1]) hsinr
    constructor <;> nlinarith
  · rw [W_terminal (le_of_not_ge hu2)]
    exact ⟨mul_nonneg hD₀ hsind, by linarith⟩

/-- The complete signed-kernel envelope used to control active-array spread. -/
theorem W_abs_bound {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    |W u| ≤ (101 / 100 : ℝ) * (heptagonL - u) := by
  by_cases hearly : u ≤ active
  · obtain ⟨hl, hh⟩ := W_early_bounds hu.1 hearly
    have ht := node_bounds 1
    norm_num [nodeLower, nodeUpper, node] at ht
    apply abs_le.mpr
    constructor <;> linarith [HeptagonRoot.angle_bounds.1]
  · obtain ⟨hl, hh⟩ := W_late_bounds (le_of_not_ge hearly) hu.2
    rw [abs_of_nonneg hl]
    nlinarith [hu.2]

theorem middle_polynomial {d : ℝ} (hd₀ : 46 / 1000 ≤ d) (hd₁ : d ≤ 67 / 1000) :
    (303 / 1000 : ℝ) * d + 329 / 10000 + (7 / 10 : ℝ) * (21 / 1000 : ℝ) ^ 3 / 6 <
      (3 / 20 : ℝ) * (7 * d - (7 * d) ^ 3 / 6) := by
  have hdpos : 0 ≤ d := by linarith
  have hd2 := pow_le_pow_left₀ hdpos hd₁ 2
  have hfactor : 0 ≤ (747 / 1000 : ℝ) - (343 / 40 : ℝ) *
      (d ^ 2 + d * (46 / 1000) + (46 / 1000 : ℝ) ^ 2) := by nlinarith
  have hp := mul_nonneg (sub_nonneg.mpr hd₀) hfactor
  nlinarith

theorem terminal_polynomial {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 47 / 1000) :
    (1003 / 1000 : ℝ) * d < (3 / 20 : ℝ) * (7 * d - (7 * d) ^ 3 / 6) := by
  have hd2 := pow_le_pow_left₀ hd₀.le hd₁ 2
  have hd3 : d ^ 3 ≤ (47 / 1000 : ℝ) ^ 2 * d := by
    nlinarith [mul_le_mul_of_nonneg_right hd2 hd₀.le]
  nlinarith

/-- The isosceles active-average slope, on the full closed sector. -/
theorem W_seventh_bound {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    W u ≤ (3 / 20 : ℝ) * Real.cos (7 * u) := by
  rcases hu.2.eq_or_lt with heq | hlt
  · rw [heq, W_at_L, HeptagonCalibration.cosine_complement]
    simp
  have h₀ := node_bounds 0
  have ht := node_bounds 1
  have h₂ := node_bounds 2
  norm_num [nodeLower, nodeUpper, node] at h₀ ht h₂
  by_cases hearly : u ≤ active
  · have hW := (W_early_bounds hu.1 hearly).2
    have hsmall : u ≤ 160 / 1000 := by linarith
    have hu2 := pow_le_pow_left₀ hu.1 hsmall 2
    have hc := Real.one_sub_sq_div_two_le_cos (7 * u)
    nlinarith
  have hlate : active ≤ u := le_of_not_ge hearly
  by_cases hu2 : u ≤ node 2
  · rw [W_third hlate hu2, HeptagonCalibration.cosine_complement]
    let d := heptagonL - u
    let r := node 2 - u
    have hd₀ : 46 / 1000 ≤ d := by dsimp [d]; linarith [node_complement]
    have hd₁ : d ≤ 67 / 1000 := by dsimp [d]; linarith [HeptagonRoot.angle_bounds.2]
    have hr₀ : 0 ≤ r := by dsimp [r]; linarith
    have hr₁ : r ≤ 21 / 1000 := by dsimp [r]; linarith
    have hdr : d - r ≤ 47 / 1000 := by dsimp [d, r]; linarith [node_complement]
    have hdp : 0 ≤ d := by linarith
    have hsind := mul_le_mul_of_nonneg_left (Real.sin_le hdp) (by linarith [terminal_bounds.1] : 0 ≤ terminal)
    have hDu := mul_le_mul_of_nonneg_right terminal_bounds.2.le hdp
    have hsinr := Real.sin_ge_sub_cube hr₀
    have hsinr₀ : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr₀
      (by linarith [Real.pi_gt_d6])
    have hcoeff := mul_le_mul_of_nonneg_right inv_s_bounds.1.le hsinr₀
    have hr3 := pow_le_pow_left₀ hr₀ hr₁ 3
    have hW : terminal * Real.sin d - (1 / s) * Real.sin r ≤
        (303 / 1000 : ℝ) * d + 329 / 10000 + (7 / 10 : ℝ) * (21 / 1000 : ℝ) ^ 3 / 6 := by nlinarith
    have hs7 := Real.sin_ge_sub_cube (show 0 ≤ 7 * d by positivity)
    have hpoly := middle_polynomial hd₀ hd₁
    nlinarith
  · rw [W_terminal (le_of_not_ge hu2), HeptagonCalibration.cosine_complement]
    let d := heptagonL - u
    have hd₀ : 0 < d := by dsimp [d]; linarith
    have hd₁ : d ≤ 47 / 1000 := by dsimp [d]; linarith [node_complement]
    have hsind := mul_le_mul_of_nonneg_left (Real.sin_le hd₀.le)
      (by linarith [terminal_bounds.1] : 0 ≤ terminal)
    have hDu := mul_le_mul_of_nonneg_right terminal_bounds.2.le hd₀.le
    have hs7 := Real.sin_ge_sub_cube (show 0 ≤ 7 * d by positivity)
    have hpoly := terminal_polynomial hd₀ hd₁
    nlinarith

theorem calibration_gt_neg_half {u : ℝ} (hu : u ∈ Icc 0 heptagonL) : -(1 / 2 : ℝ) < calibration u := by
  have hW : W u ≤ (101 / 100 : ℝ) * heptagonL :=
    (le_abs_self _).trans ((W_abs_bound hu).trans (by nlinarith [hu.1]))
  have hWquarter : W u ≤ 1 / 4 := by linarith [HeptagonRoot.angle_bounds.2]
  have hprod := mul_le_mul_of_nonneg_left hWquarter factor_bounds.1.le
  unfold calibration
  linarith [HeptagonCalibration.reference_nonneg hu, factor_bounds.2]

theorem calibration_at_endpoint (j : Fin 4) :
    (1 / 20 : ℝ) * (heptagonL - endpoint j) < calibration (endpoint j) := by
  unfold calibration
  rw [W_at_endpoint]
  exact endpoint_calibration j

theorem calibration_at_L : calibration heptagonL = 0 := by
  simp [calibration, W_at_L, HeptagonCalibration.reference_at_L]

def rightEndpoint : Fin 4 → ℝ := ![node 0, node 1, node 2, heptagonL]
def harmonicA : Fin 4 → ℝ :=
  ![heptagonCircumradius - factor * initial,
    heptagonCircumradius - factor * (initial - (1 / s) * Real.sin (node 0)),
    heptagonCircumradius - factor * (terminal * Real.sin heptagonL - (1 / s) * Real.sin (node 2)),
    heptagonCircumradius - factor * terminal * Real.sin heptagonL]
def harmonicB : Fin 4 → ℝ :=
  ![0, -factor * (1 / s) * Real.cos (node 0),
    -factor * ((1 / s) * Real.cos (node 2) - terminal * Real.cos heptagonL),
    factor * terminal * Real.cos heptagonL]

theorem piece_formula (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (endpoint j) (rightEndpoint j)) :
    calibration u = HarmonicCell.value (-1 / 2) (harmonicA j) (harmonicB j) u := by
  fin_cases j
  · rw [calibration, W_initial hu.2]
    simp [HeptagonCalibration.reference, HarmonicCell.value, harmonicA, harmonicB]
    <;> ring
  · rw [calibration, W_second hu.1 hu.2]
    simp only [HeptagonCalibration.reference, HarmonicCell.value, harmonicA, harmonicB, Real.sin_sub]
    ring
  · rw [calibration, W_third hu.1 hu.2]
    simp only [HeptagonCalibration.reference, HarmonicCell.value, harmonicA, harmonicB, Real.sin_sub]
    ring
  · rw [calibration, W_terminal hu.1]
    simp only [HeptagonCalibration.reference, HarmonicCell.value, harmonicA, harmonicB, Real.sin_sub]
    ring

theorem piece_in_sector (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (endpoint j) (rightEndpoint j)) :
    u ∈ Icc 0 heptagonL := by
  obtain ⟨h0, h01, h12, h2⟩ := node_order
  fin_cases j <;> dsimp [endpoint, rightEndpoint] at hu <;> constructor <;> linarith [hu.1, hu.2]

theorem piece_nondegenerate (j : Fin 4) : endpoint j < rightEndpoint j := by
  obtain ⟨h0, h01, h12, h2⟩ := node_order
  fin_cases j <;> simp only [endpoint, rightEndpoint] <;> assumption

theorem piece_calibration (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (endpoint j) (rightEndpoint j)) :
    (1 / 20 : ℝ) * (heptagonL - u) ≤ calibration u := by
  have hne := piece_nondegenerate j
  have hl : endpoint j ∈ Icc (endpoint j) (rightEndpoint j) := ⟨le_rfl, hne.le⟩
  have hr : rightEndpoint j ∈ Icc (endpoint j) (rightEndpoint j) := ⟨hne.le, le_rfl⟩
  rw [piece_formula j hu]
  apply HarmonicCell.affine_lower_of_endpoints hne hu
  · intro v hv
    rw [← piece_formula j hv]
    exact (calibration_gt_neg_half (piece_in_sector j hv)).le
  · rw [← piece_formula j hl]
    exact (calibration_at_endpoint j).le
  · rw [← piece_formula j hr]
    fin_cases j
    · exact (calibration_at_endpoint 1).le
    · exact (calibration_at_endpoint 2).le
    · exact (calibration_at_endpoint 3).le
    · simp [rightEndpoint, calibration_at_L]

theorem calibration_lower {u : ℝ} (hu : u ∈ Icc 0 heptagonL) :
    (1 / 20 : ℝ) * (heptagonL - u) ≤ calibration u := by
  by_cases h0 : u ≤ node 0
  · exact piece_calibration 0 ⟨hu.1, h0⟩
  have h0' : node 0 ≤ u := le_of_not_ge h0
  by_cases h1 : u ≤ node 1
  · exact piece_calibration 1 ⟨h0', h1⟩
  have h1' : node 1 ≤ u := le_of_not_ge h1
  by_cases h2 : u ≤ node 2
  · exact piece_calibration 2 ⟨h1', h2⟩
  · exact piece_calibration 3 ⟨le_of_not_ge h2, hu.2⟩

theorem weighted_calibration (v : ℝ → ℝ) (hv : IntervalIntegrable v volume 0 heptagonL)
    (hv₀ : ∀ u ∈ Icc 0 heptagonL, 0 ≤ v u) :
    (1 / 20 : ℝ) * (∫ u in 0..heptagonL, (heptagonL - u) * v u) ≤
      ∫ u in 0..heptagonL, calibration u * v u := by
  have hq := hv.continuousOn_mul calibration_continuous.continuousOn
  have hc : Continuous (fun u : ℝ => (1 / 20 : ℝ) * (heptagonL - u)) := by fun_prop
  have hcv := hv.continuousOn_mul hc.continuousOn
  have h := intervalIntegral.integral_mono_on heptagonL_pos.le hcv hq
    (fun u hu => mul_le_mul_of_nonneg_right (calibration_lower hu) (hv₀ u hu))
  simpa only [mul_assoc, intervalIntegral.integral_const_mul] using h

theorem weighted_absolute (v : ℝ → ℝ) (hv : IntervalIntegrable v volume 0 heptagonL)
    (hv₀ : ∀ u ∈ Icc 0 heptagonL, 0 ≤ v u) :
    |∫ u in 0..heptagonL, W u * v u| ≤
      (101 / 100 : ℝ) * (∫ u in 0..heptagonL, (heptagonL - u) * v u) := by
  have hW := hv.continuousOn_mul W_continuous.continuousOn
  have hc : Continuous (fun u : ℝ => (101 / 100 : ℝ) * (heptagonL - u)) := by fun_prop
  have hcv := hv.continuousOn_mul hc.continuousOn
  have h := intervalIntegral.integral_mono_on heptagonL_pos.le hW.abs hcv (fun u hu => by
    rw [abs_mul, abs_of_nonneg (hv₀ u hu)]
    exact mul_le_mul_of_nonneg_right (W_abs_bound hu) (hv₀ u hu))
  have hleft := intervalIntegral.abs_integral_le_integral_abs (f := fun u => W u * v u) heptagonL_pos.le
  have he : (∫ u in 0..heptagonL, (101 / 100 : ℝ) * (heptagonL - u) * v u) =
      (101 / 100 : ℝ) * ∫ u in 0..heptagonL, (heptagonL - u) * v u := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [he] at h
  exact hleft.trans h

theorem weighted_slope (v : ℝ → ℝ) (hv : IntervalIntegrable v volume 0 heptagonL)
    (hv₀ : ∀ u ∈ Icc 0 heptagonL, 0 ≤ v u) :
    (∫ u in 0..heptagonL, W u * v u) ≤
      (3 * Real.pi / 560) *
        ((28 / Real.pi) * ∫ u in 0..heptagonL, Real.cos (7 * u) * v u) := by
  have hW := hv.continuousOn_mul W_continuous.continuousOn
  have hc : Continuous (fun u : ℝ => (3 / 20 : ℝ) * Real.cos (7 * u)) := by fun_prop
  have hcv := hv.continuousOn_mul hc.continuousOn
  have h := intervalIntegral.integral_mono_on heptagonL_pos.le hW hcv
    (fun u hu => mul_le_mul_of_nonneg_right (W_seventh_bound hu) (hv₀ u hu))
  have he : (∫ u in 0..heptagonL, (3 / 20 : ℝ) * Real.cos (7 * u) * v u) =
      (3 / 20 : ℝ) * ∫ u in 0..heptagonL, Real.cos (7 * u) * v u := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [he] at h
  have hconstant : (3 * Real.pi / 560) * (28 / Real.pi) = (3 / 20 : ℝ) := by
    field_simp [ne_of_gt Real.pi_pos]
    <;> ring
  simpa only [← mul_assoc, hconstant] using h

end Linderholm.HeptagonIsoCalibration
