/-
Copyright (c) 2026 The-Anh Vu-Le.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Linderholm.HeptagonCalibrationData

/-!
# The exact dihedral Green kernel at the active right triangle

This is the positive Neumann--Dirichlet Green kernel on the actual sector
`[0, pi/14]`. Its active combination is evaluated on all four closed pieces.
Both the jump formula and the terminal expression are proved algebraically
from min/max, including the switch endpoints. Uncompiled source draft.
-/

@[expose] public section
noncomputable section

open Set

namespace Linderholm.HeptagonCalibration

def green (x u : ℝ) : ℝ :=
  Real.cos (min x u) * Real.sin (heptagonL - max x u) / Real.cos heptagonL

def hinge (x u : ℝ) : ℝ := if x ≤ u then Real.sin (u - x) else 0

def W (z u : ℝ) : ℝ :=
  -Real.cos (heptagonAlpha z) * green (knot z 0) u +
    Real.sin (heptagonAlpha z) * green (knot z 1) u + green (knot z 2) u

def calibration (z u : ℝ) : ℝ := reference u - calibrationFactor z * W z u

theorem green_left {x u : ℝ} (h : u ≤ x) :
    green x u = Real.cos u * Real.sin (heptagonL - x) / Real.cos heptagonL := by
  simp [green, min_eq_right h, max_eq_left h]

theorem green_right {x u : ℝ} (h : x ≤ u) :
    green x u = Real.cos x * Real.sin (heptagonL - u) / Real.cos heptagonL := by
  simp [green, min_eq_left h, max_eq_right h]

theorem hinge_of_le {x u : ℝ} (h : u ≤ x) : hinge x u = 0 := by
  by_cases hx : x ≤ u
  · have he := le_antisymm hx h
    simp [hinge, he]
  · simp [hinge, hx]

theorem hinge_of_ge {x u : ℝ} (h : x ≤ u) : hinge x u = Real.sin (u - x) := by
  simp [hinge, h]

theorem green_jump (x u : ℝ) :
    green x u = Real.sin (heptagonL - x) / Real.cos heptagonL * Real.cos u - hinge x u := by
  by_cases h : x ≤ u
  · rw [green_right h, hinge_of_ge h]
    simp only [Real.sin_sub]
    field_simp [ne_of_gt heptagon_cos_pos]
    <;> ring
  · have h' : u ≤ x := le_of_not_ge h
    rw [green_left h', hinge_of_le h']
    ring

theorem green_continuous (x : ℝ) : Continuous (green x) := by
  unfold green
  fun_prop

theorem W_continuous (z : ℝ) : Continuous (W z) := by
  unfold W
  exact (((green_continuous (knot z 0)).const_mul (-Real.cos (heptagonAlpha z))).add
    ((green_continuous (knot z 1)).const_mul (Real.sin (heptagonAlpha z)))).add
      (green_continuous (knot z 2))

theorem calibration_continuous (z : ℝ) : Continuous (calibration z) := by
  unfold calibration reference
  exact ((Real.continuous_cos.const_mul heptagonCircumradius).sub continuous_const).sub
    ((W_continuous z).const_mul (calibrationFactor z))

theorem W_jump (z u : ℝ) : W z u = omega z * Real.cos u +
    Real.cos (heptagonAlpha z) * hinge (knot z 0) u -
    Real.sin (heptagonAlpha z) * hinge (knot z 1) u - hinge (knot z 2) u := by
  unfold W
  rw [green_jump, green_jump, green_jump]
  have h := (knot_complement z).1
  rw [show heptagonL - knot z 0 = knot z 1 by linarith,
    show heptagonL - knot z 1 = knot z 0 by linarith]
  unfold omega
  ring

theorem W_initial {z u : ℝ} (hz : RootSpecification z) (hu : u ≤ knot z 0) :
    W z u = omega z * Real.cos u := by
  obtain ⟨_, h01, h12, _⟩ := knot_order hz
  rw [W_jump, hinge_of_le hu, hinge_of_le (hu.trans h01.le),
    hinge_of_le (hu.trans (h01.trans h12).le)]
  ring

theorem W_second {z u : ℝ} (hz : RootSpecification z)
    (hu₀ : knot z 0 ≤ u) (hu₁ : u ≤ knot z 1) :
    W z u = omega z * Real.cos u +
      Real.cos (heptagonAlpha z) * Real.sin (u - knot z 0) := by
  rw [W_jump, hinge_of_ge hu₀, hinge_of_le hu₁,
    hinge_of_le (hu₁.trans (knot_order hz).2.2.1.le)]
  ring

theorem W_third {z u : ℝ} (hz : RootSpecification z)
    (hu₀ : knot z 1 ≤ u) (hu₁ : u ≤ knot z 2) :
    W z u = terminal z * Real.sin (heptagonL - u) - Real.sin (knot z 2 - u) := by
  have h0 : knot z 0 ≤ u := (knot_order hz).2.1.le.trans hu₀
  unfold W terminal
  rw [green_right h0, green_right hu₀, green_left hu₁]
  simp only [Real.sin_sub]
  field_simp [ne_of_gt heptagon_cos_pos]
  <;> ring

theorem W_terminal {z u : ℝ} (hz : RootSpecification z) (hu : knot z 2 ≤ u) :
    W z u = terminal z * Real.sin (heptagonL - u) := by
  have h1 : knot z 1 ≤ u := (knot_order hz).2.2.1.le.trans hu
  have h0 : knot z 0 ≤ u := (knot_order hz).2.1.le.trans h1
  unfold W terminal
  rw [green_right h0, green_right h1, green_right hu]
  ring

theorem W_at_endpoint {z : ℝ} (hz : RootSpecification z) (j : Fin 4) :
    W z (endpoint z j) = endpointW z j := by
  obtain ⟨h0, h01, h12, h2⟩ := knot_order hz
  fin_cases j
  · simpa [endpoint, endpointW] using W_initial hz h0.le
  · exact W_initial hz le_rfl
  · exact W_second hz h01.le le_rfl
  · exact W_terminal hz le_rfl

theorem W_at_L {z : ℝ} (hz : RootSpecification z) : W z heptagonL = 0 := by
  rw [W_terminal hz (knot_order hz).2.2.2.le]
  simp

theorem reference_nonneg {u : ℝ} (hu : u ∈ Icc 0 heptagonL) : 0 ≤ reference u := by
  have hc : Real.cos heptagonL ≤ Real.cos u :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu.1
      (by unfold heptagonL; linarith [Real.pi_pos]) hu.2
  have hr : heptagonCircumradius * Real.cos heptagonL = 1 / 2 := by
    unfold heptagonCircumradius
    field_simp [ne_of_gt heptagon_cos_pos]
  have hm := mul_le_mul_of_nonneg_left hc heptagonCircumradius_pos.le
  unfold reference
  linarith

theorem reference_at_L : reference heptagonL = 0 := by
  unfold reference heptagonCircumradius
  field_simp [ne_of_gt heptagon_cos_pos]
  <;> ring

theorem calibration_at_L {z : ℝ} (hz : RootSpecification z) : calibration z heptagonL = 0 := by
  simp [calibration, W_at_L hz, reference_at_L]

theorem calibration_at_endpoint {z : ℝ} (hz : RootSpecification z) (j : Fin 4) :
    (11 / 250 : ℝ) * (heptagonL - endpoint z j) < calibration z (endpoint z j) := by
  unfold calibration
  rw [W_at_endpoint hz]
  exact endpoint_calibration hz j

end Linderholm.HeptagonCalibration
